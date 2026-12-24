import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneSeedOpen
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneNormalizedWindows

/-! Existence of normalized windows on the same actual complex atlas,
with the analytic coefficient read from the chosen determinant frame. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving

open WP.AlgebraicGeometry.MarkedCurves.Deligne
open WP.AlgebraicGeometry.MarkedCurves.Deligne.Symbol

variable {g n d u v : ℕ} {ι : Type} {Y : ι → Family g n}
    {P : Pieces Y d} {R : P.Pairs} {k : DetFrames P}
    {i j : Index Y} {x y : Model d}

theorem actual_normal_windows (k : DetFrames P) (hr : 2 < 2 * g + n) :
    Nonempty (NormalWindows k) := by
  apply normalized_windows hr
  intro i x _ R hR L _
  exact Split.Vanishing.split_open L hr

def actualWindows (k : DetFrames P) (hr : 2 < 2 * g + n) : NormalWindows k :=
  Classical.choice (actual_normal_windows k hr)

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving
