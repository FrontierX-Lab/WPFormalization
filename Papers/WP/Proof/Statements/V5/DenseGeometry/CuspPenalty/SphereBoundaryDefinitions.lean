import Mathlib.Data.Fin.Basic
import Mathlib.Data.Real.Basic

noncomputable section
namespace WP.V5.DenseGeometry

/-- One physical boundary of length L and N-1 cusp boundaries, with no
factor-two reparameterization of the physical length. -/
def oneBoundaryLengths (N : ℕ) (L : ℝ) : Fin N → ℝ :=
  fun i => if i.val = 0 then L else 0


end WP.V5.DenseGeometry
