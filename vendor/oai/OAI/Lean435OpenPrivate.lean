import Lean.Elab.Command

/- A compatibility command for importing selected private names from a
specific non-module file, after regrouping the original source files.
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
