import Lean
open Lean

def dataAt (p : String) : IO ModuleData := do
  let ds ← readModuleDataParts #[System.FilePath.mk p]
  if h : ds.size = 1 then return ds[0].1 else throw <| IO.userError p

def main (ms : List String) : IO UInt32 := do
  for m in ms do
    let a ← dataAt ("lib/JSP1045/" ++ m ++ ".olean")
    let b ← dataAt ("edges0815/JSP1045/" ++ m ++ ".olean")
    unless a.imports == b.imports do throw <| IO.userError s!"imports {m}"
    let mut prev : Std.HashMap Name ConstantInfo := {}
    for ci in a.constants do prev := prev.insert ci.name ci
    for ci in b.constants do
      let some old := prev[ci.name]? | throw <| IO.userError s!"extra {ci.name}"
      unless ci.levelParams == old.levelParams && ci.type == old.type &&
          ci.value? (allowOpaque := true) == old.value? (allowOpaque := true) do
        throw <| IO.userError s!"changed {ci.name}"
      prev := prev.erase ci.name
    unless prev.isEmpty do throw <| IO.userError s!"missing {m}"
    IO.println s!"{m} matched {b.constants.size} names, type parameters, types and bodies"
  return 0
