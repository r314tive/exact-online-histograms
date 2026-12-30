import Lean
open Lean
/-! Compute the transitive import closure of the published 19 Mathlib roots,
using Lean's own import loader on the pinned local package objects. -/
unsafe def main (args : List String) : IO Unit := do
  unless args.length == 19 do throw <| IO.userError "expected 19 cache roots"
  initSearchPath (← findSysroot)
  let roots := args.toArray.map fun s => ({module := s.toName} : Import)
  let (_, graph) ← withImporting do (importModulesCore roots).run
  for n in graph.moduleNames do IO.println s!"{n}"
