module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Tactic.DeriveFintype

@[expose] public section

/-! # Local types for the sum over rooted numbered maps -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace PortGraph

/-- Root flag and ordered list of port directions. Numbers start at zero and
`true` denotes the head port of an oriented edge. -/
structure MapType where
  degree : Fin 5
  root : Bool
  direction : Fin degree.val → Bool
  deriving DecidableEq, Fintype

end PortGraph

end SpectralBooks
end LinearAlgebra
end OAI
