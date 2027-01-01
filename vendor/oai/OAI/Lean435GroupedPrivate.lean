module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
public import Lean.Elab.Command
public meta import Lean.Elab.Command

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- Resolve each private alias inside the specified bundle. A suffix
must identify a unique declaration, unless the namespace is explicit.
All aliases are local to the surrounding section. -/

open Lean Elab Command in
elab "openGroupedPrivate " src:ident " (" ids:ident+ ")" : command => do
  let env ← getEnv
  let some idx := env.getModuleIdx? src.getId | throwErrorAt src "no such module"
  let names := env.header.moduleData[idx]!.constNames
  let here ← getCurrNamespace
  for id in ids do
    let n := id.getId
    let guess := mkPrivateNameCore src.getId (here ++ n)
    let candidates := names.filter fun k =>
      isPrivateName k && n.isSuffixOf (privateToUserName k)
    let target ← if candidates.contains guess then pure guess
      else if let [k] := candidates.toList then pure k
      else throwErrorAt id "expected a unique private declaration for {n}, got {candidates}"
    modifyScope fun scope => { scope with openDecls := .explicit n target :: scope.openDecls }

open Lean Elab Command in
elab "openGroupedAlias " src:ident " (" orig:ident " => " id:ident ")" : command => do
  let env ← getEnv
  let target := mkPrivateNameCore src.getId orig.getId
  unless env.contains target do throwErrorAt orig "unknown private declaration {target}"
  modifyScope fun scope => { scope with openDecls := .explicit id.getId target :: scope.openDecls }
