module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
public import Lean.Elab.Command
public meta import Lean.Elab.Command

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- A compatibility command for importing selected private names from a
specific source file, after regrouping the original source files.
Only the current section's open declarations change. -/

open Lean Elab Command in
elab "openPlanePrivate " src:ident " (" ids:ident+ ")" : command => do
  let env ← getEnv
  let ns ← getCurrNamespace
  for id in ids do
    let n := id.getId
    let target := mkPrivateNameCore src.getId (ns ++ n)
    unless env.contains target do
      throwErrorAt id "unknown private name {target}"
    modifyScope fun scope => { scope with openDecls := .explicit n target :: scope.openDecls }
