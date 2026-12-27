import Lean
open Lean
def main (args : List String) : IO UInt32 := do
  let former := "OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates.Direct.Question.PairedAreas.contained._proof_1_1".toName
  let mut seen : Std.HashMap Name (String × ConstantInfo) := {}
  let mut equal := 0
  let mut count := 0
  let mut values := 0
  let mut failures := 0
  for m in args do
    let file := "lib/JSP1045/" ++ m ++ ".olean"
    let mut paths := #[System.FilePath.mk file]
    for ext in [".server", ".private"] do
      let p := System.FilePath.mk (file ++ ext)
      if ← p.pathExists then paths := paths.push p
    let ds ← readModuleDataParts paths
    for (part, _) in ds.toList.reverse.take 1 do
      for ci in part.constants do
        count := count + 1
        if let some (n, prior) := seen[ci.name]? then
          if prior.type == ci.type && prior.value? (allowOpaque := true) == ci.value? (allowOpaque := true) then
            equal := equal + 1
          else
            failures := failures + 1
            IO.println s!"CONFLICT {m} {n} {ci.name}"
        seen := seen.insert ci.name (m, ci)
        let mut problem := ci.type.hasSorry || ci.type.getUsedConstants.contains former
        if let .axiomInfo _ := ci then problem := true
        if let some v := ci.value? (allowOpaque := true) then
          values := values + 1
          if v.hasSorry || v.getUsedConstants.contains former then problem := true
        if problem then
          failures := failures + 1
          IO.println s!"FAIL {m} {ci.name}"
  IO.println s!"Scanned {args.length} local modules, {count} entries, {values} bodies, {equal} repeated matching entries, {failures} failures"
  return if failures == 0 then 0 else 1
