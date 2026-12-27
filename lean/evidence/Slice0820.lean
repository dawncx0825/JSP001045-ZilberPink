/-
Copyright (c) 2023 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison, Sebastian Ullrich

Adapted from lean4 v4.34.1 LeanChecker.lean for JSP1045.
A single kernel environment checks a connected set of local modules.
The import frontier is trusted, the named slice itself is excluded from
that environment. Reject indirect imports back into the slice.
-/
import Lean.CoreM
import Lean.Replay

open Lean

def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let names := args.toArray.map String.toName
  if names.isEmpty then throw <| IO.userError "no modules"
  let mut inputs : Array Import := #[]
  let mut localDecls : Array ConstantInfo := #[]
  for moduleName in names do
    let file ← findOLean moduleName
    let mut paths := #[file]
    for level in [OLeanLevel.server, OLeanLevel.private] do
      let f := level.adjustFileName file
      if ← f.pathExists then paths := paths.push f
    let parts ← readModuleDataParts paths
    if h : parts.size = 0 then throw <| IO.userError "no data" else
    for imp in parts[0].1.imports do
      unless names.contains imp.module || inputs.contains imp do inputs := inputs.push imp
    let md := parts[parts.size-1].1
    IO.println s!"input {moduleName} {md.constants.size} declarations"
    for ci in md.constants do
      if let .axiomInfo _ := ci then throw <| IO.userError s!"axiom {ci.name}"
      if ci.type.hasSorry || (ci.value? (allowOpaque := true)).any Expr.hasSorry then
        throw <| IO.userError s!"placeholder {ci.name}"
      localDecls := localDecls.push ci
  let (_, st) ← importModulesCore inputs |>.run
  let env ← finalizeImport st inputs {} 0 false false (isModule := true)
  for n in names do
    if env.header.moduleNames.contains n then
      throw <| IO.userError s!"slice reimported through frontier: {n}"
  let mut seen : Std.HashMap Name ConstantInfo := {}
  let mut newConstants := {}
  for ci in localDecls do
    if env.contains ci.name then
      let some other := env.toKernelEnv.find? ci.name | throw <| IO.userError s!"not found {ci.name}"
      match other,ci with
      | .thmInfo a,.thmInfo b =>
        unless a.levelParams == b.levelParams && a.type == b.type && a.value == b.value do
          throw <| IO.userError s!"different overlapping proofs {ci.name}"
        IO.println s!"identical imported theorem {ci.name}"
        continue
      | _,_ => throw <| IO.userError s!"overlap is not a theorem {ci.name}"
    if let some prev := seen[ci.name]? then
      if prev.levelParams != ci.levelParams || prev.type != ci.type || prev.value? (allowOpaque := true) != ci.value? (allowOpaque := true) then
        throw <| IO.userError s!"conflicting declarations {ci.name}"
    seen := seen.insert ci.name ci
    newConstants := newConstants.insert ci.name ci
  IO.println s!"checking {localDecls.size} entries including any identical imported theorems"
  (← IO.getStdout).flush
  discard <| env.toKernelEnv.replay newConstants
  IO.println s!"replayed {names.size} modules"
  return 0
