import Lean

/-! Inspect a single, self-contained Mathlib module in a fresh process.
The list of theorem names comes from the manifest in runlean.py. -/

open Lean

def inspectTheorem (env : Environment) (n : Name) : IO Unit := do
  let some (.thmInfo _) := env.toKernelEnv.find? n
    | throw <| IO.userError s!"not a registered theorem: {n}"
  let (_, report) := ((CollectAxioms.collect n).run env).run {}
  let allowed := #[`propext, `Quot.sound, `Classical.choice]
  unless report.axioms.all (allowed.contains ·) do
    throw <| IO.userError s!"unexpected dependencies: {report.axioms}"
  let deps := allowed.filter (report.axioms.contains ·)
  IO.println s!"TERM {n} {deps}"

unsafe def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let path := args.head!
  let lines := (← IO.FS.readFile path).splitOn "\n"
  let header := lines.takeWhile (·.startsWith "import Mathlib.")
  unless !header.isEmpty && !args.tail!.isEmpty do
    throw <| IO.userError "module and a nonempty theorem list required"
  let deps := header.map fun l => ({module := ((l.drop 7).trim.toName)} : Import)
  let imports := #[{module := `Init}] ++ deps.toArray
  let opts := Lean.internal.cmdlineSnapshots.setIfNotSet
    (Elab.async.set (warningAsError.set {} true) false) true
  enableInitializersExecution
  let env ← withImporting do importModules imports opts 0 (loadExts := true)
  unless env.header.trustLevel == 0 && !debug.skipKernelTC.get opts do
    throw <| IO.userError "expected kernel checking"
  let body := String.intercalate "\n" (lines.drop header.length)
  let name := (path.dropRight 5).toName
  let (next,msgs) ← Elab.process body (env.setMainModule name) opts (some path)
  for msg in msgs.toList do IO.println (← msg.toString)
  if msgs.hasErrors then throw <| IO.userError "elaboration failed"
  let data ← mkModuleData next
  for c in data.constants do
    if let .axiomInfo _ := c then throw <| IO.userError s!"unexpected axiom {c.name}"
    if c.type.hasSorry || (c.value? true).any Expr.hasSorry then
      throw <| IO.userError s!"placeholder {c.name}"
  for n in args.tail! do
    unless data.constants.any (fun c => c.name == n.toName) do
      throw <| IO.userError s!"theorem is not local to the module: {n}"
    inspectTheorem next n.toName
  IO.println s!"PASS {path} trust=0 declarations={data.constants.size} reports={args.length-1}"
