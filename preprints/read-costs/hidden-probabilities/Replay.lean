import Lean
import Std.Sync.Mutex

/-! A disk-bounded frontend for this finite project.
    Only the common library and its dependencies come from ordinary .olean files.
    The rest of the input consists of Lean source. Modules with the very same
    import list are processed in parallel. Each environment is built from the
    transitive closure of those imports, in Lean's depth-first order.
    No saved result for a generated block can be loaded by this frontend. -/

open Lean
namespace Replay

abbrev Modules := Std.HashMap Name ModuleData

/-- Like Lean.importModulesCore, with module data already in memory. -/
partial def collect (known : Modules) (imports : Array Import) : ImportStateM Unit := do
  for i in imports do
    if i.runtimeOnly || (← get).moduleNameSet.contains i.module then continue
    let some data := known[i.module]? | throw <| IO.userError s!"missing import {i.module}"
    modify fun s => { s with moduleNameSet := s.moduleNameSet.insert i.module }
    collect known data.imports
    modify fun s => { s with moduleNames := s.moduleNames.push i.module, moduleData := s.moduleData.push data }

def readSource (path : String) : IO String :=
  if path.endsWith ".gz" then IO.Process.run {cmd := "gzip", args := #["-dc", path]}
  else IO.FS.readFile path

/-- The project generator writes one plain import per line at the very top. -/
def splitSource (src : String) : Array Import × String := Id.run do
  let lines := src.splitOn "\n"
  let header := lines.takeWhile (·.startsWith "import ")
  let imports := header.map fun l => ({module := ((l.drop 7).trim.toName)} : Import)
  return (#[{module := `Init}] ++ imports.toArray, String.intercalate "\n" (lines.drop header.length))

/-- Inspect actual registered theorems, in addition to the human-readable reports. -/
def endpoints (env : Environment) (path : String) (name : Name) : IO Unit := do
  let mut names := #[]
  if path.endsWith "Result.lean" then
    names := #[((`CF6753.Sparse ++ name.getPrefix.getString!.toName).str "win")]
  else if path.endsWith "Through15.lean" || path.endsWith "FinalAudit.lean" then
    names := #[`CF6753.Sparse.Horizon.simultaneous15, `CF6753.Sparse.Horizon.allFifteen,
      `CF6753.Sparse.Horizon.delta15]
  else if path.endsWith "LayerIn.lean" then
    names := #[`CF6753.Sparse.T50000_10.layer]
  else if path.endsWith "Bias15.lean" then
    names := #[`CF6753.PrivateCoin.spread15,
      `CF6753.PrivateCoin.strict15,
      `CF6753.PrivateCoin.all_biases,
      `CF6753.PrivateCoin.region15,
      `CF6753.PrivateCoin.projection15,
      `CF6753.PrivateCoin.hidden15,
      `CF6753.PrivateCoin.both15,
      `CF6753.PrivateCoin.exact_both,
      `CF6753.PrivateCoin.full_class,
      `CF6753.PrivateCoin.traces15,
      `CF6753.PrivateCoin.joint15,
      `CF6753.PrivateCoin.exact_triple,
      `CF6753.PrivateCoin.spectrum15,
      `CF6753.PrivateCoin.open_top15,
      `CF6753.PrivateCoin.open_bottom15]
  for n in names do
    let some (.thmInfo _) := env.toKernelEnv.find? n
      | throw <| IO.userError s!"no such checked theorem: {n}"
    let (_,report) := ((CollectAxioms.collect n).run env).run {}
    let allowed := #[`propext, `Quot.sound, `Classical.choice]
    unless report.axioms.size == allowed.size && allowed.all (report.axioms.contains ·) do
      throw <| IO.userError s!"unexpected dependencies of {n}: {report.axioms}"
    IO.println s!"THEOREM {n} verified dependencies"

def check (env : Environment) (opts : Options) (path : String) : IO (Name × ModuleData) := do
  let name := ((path.replace ".gz" "").replace ".lean" "" |>.replace "/" ".").toName
  let (imports,body) := splitSource (← readSource path)
  unless imports.map (·.module) == env.header.imports.map (·.module) do
    throw <| IO.userError s!"wrong batch for {path}"
  unless env.header.trustLevel == 0 && !debug.skipKernelTC.get opts do
    throw <| IO.userError "expected kernel checking"
  let audit := path.startsWith "tests/" || path.endsWith "Result.lean" || path.endsWith "Through15.lean" || path.endsWith "FinalAudit.lean" || path.endsWith "Bias15.lean" || path.endsWith "LayerIn.lean"
  -- One dependency report for each result and the final statements is sufficient.
  let input := if audit then body else
    String.intercalate "\n" ((body.splitOn "\n").filter (!·.startsWith "#print axioms "))
  let (next,msgs) ← Elab.process input (env.setMainModule name) opts (some path)
  if audit || msgs.hasErrors then
    for m in msgs.toList do IO.println (← m.toString)
  if msgs.hasErrors then throw <| IO.userError s!"failed: {path}"
  -- This forces the checked kernel environment, including all declarations.
  let data ← mkModuleData next
  for c in data.constants do
    if let .axiomInfo _ := c then throw <| IO.userError s!"unexpected axiom {c.name}"
    -- Lean emits unsafe compiler helpers even for an ordinary definition.
    let stage := match c.name with
      | .str _ n => n.startsWith "_cstage"
      | _ => false
    if (c.isUnsafe && !stage) || c.type.hasSorry || (c.value? true).any Expr.hasSorry then
      throw <| IO.userError s!"unexpected declaration {c.name}"
  if audit then endpoints next path name
  IO.println s!"CHECKED {path} constants={data.constants.size} time={← IO.monoMsNow}"
  (← IO.getStdout).flush
  return (name, {data with constants := ShareCommon.shareCommon' data.constants})

def batch (env : Environment) (opts : Options) (paths : Array String) (workers : Nat) :
    IO (Array (Name × ModuleData)) := do
  let cursor ← Std.Mutex.new (0 : Nat)
  let worker := do
    let mut parts := #[]
    repeat
      let i ← cursor.atomically (modifyGet fun n => (n,n+1))
      if h : i < paths.size then
        let res ← check env opts paths[i]
        parts := parts.push res
      else break
    pure parts
  let mut tasks := #[]
  let limit := if paths[0]!.endsWith ".gz" then min 4 workers else workers
  for _ in [:min limit paths.size] do
    tasks := tasks.push (← IO.asTask worker)
  let mut parts := #[]
  for t in tasks do
    match t.get with
    | .ok xs => parts := parts ++ xs
    | .error e => throw e
  unless parts.size == paths.size do throw <| IO.userError "incomplete batch"
  return parts

end Replay

unsafe def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let opts := Lean.internal.cmdlineSnapshots.setIfNotSet (Elab.async.set (warningAsError.set {} true) false) true
  let core : Array Import := #[{module := `Tagged}, {module := `Split.Sym}, {module := `extras.Edges},
    {module := `BatchGroups}, {module := `proofs.Attainment}, {module := `TailEntry}, {module := `SplitMark}]
  enableInitializersExecution
  let (_, start) ← withImporting do (importModulesCore core).run
  let mut known : Replay.Modules := {}
  for name in start.moduleNames, data in start.moduleData do
    known := known.insert name data
  let workers := (args.headD "4").toNat!.max 1
  let inp ← IO.getStdin
  repeat
    let line := (← inp.getLine).trim
    if line == "SMOKE" then
      unless known.contains `kernel.T50000_10.Result && known.contains `tests.Mutations15 && known.contains `LayerIn do
        throw <| IO.userError "incomplete smoke test"
      IO.println "PASS smoke only"
      return
    if line == "FINISH" then break
    if line.isEmpty then throw <| IO.userError "incomplete input"
    let paths := (line.splitOn " ").toArray
    let (imports,_) := Replay.splitSource (← Replay.readSource paths[0]!)
    if imports.size ≤ 1 then throw <| IO.userError "missing imports"
    let (_, st) ← (Replay.collect known imports).run
    enableInitializersExecution
    let env ← withImporting do finalizeImport {st with regions := start.regions} imports opts 0 false true
    let entries ← Replay.batch env opts paths workers
    for (name,data) in entries do
      if known.contains name then throw <| IO.userError s!"duplicate module {name}"
      known := known.insert name data
    IO.println s!"BATCH {entries.size} imports={st.moduleNames.size}"
    (← IO.getStdout).flush
  for name in #[`kernel.T50000_10.Result, `kernel.T41000_10.Result, `kernel.T32000_10.Result,
        `kernel.T31100_10.Result, `kernel.T22100_10.Result, `kernel.T21110_10.Result,
        `kernel.T11111_10.Result, `tests.Mutations15, `proofs.Through15, `FinalAudit, `LayerIn, `Bias15] do
    unless known.contains name do throw <| IO.userError s!"missing module {name}"
  IO.println "PASS strict replay"
