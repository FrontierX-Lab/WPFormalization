import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPRealizableCoordinates

/-! The Jacobian is exactly the Liouville density, including at singular differentials. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter WP.Geometry.Cohomology
open scoped Topology ContDiff ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource

namespace Surface

open Physical Physical.SmoothCurves Physical.Holonomy Physical.Holonomy.Goldman
open Physical.Holonomy.Goldman.Periods
open Pieces Pieces.Moving.FibreIntegral Physical.Liouville BorderedWP Origin
open scoped Matrix.Norms.Elementwise

variable {g n : ℕ}
local notation "d₀" => WP.dimension g n
local notation "V" => RealModel (WP.dimension g n)

variable {G : CofiniteSurfaceGroup} {P : PeripheralSystem G.val n}
    {D : ReferencePants G P g} (F : ClassicalFNCoordinates D 0)
    {m : RealModel (WP.dimension g n) → BorderedWP.MarkedClass P 0}
    {x : RealModel (WP.dimension g n)}
local notation "X₀" => BorderedWP.MarkedClass P 0

theorem oriented_determinant (h : ContDiffAt ℝ 1 (coords F ∘ m) x)
    (α : Alt d₀ 2) (hα : ∀ v w, α ![v, w] = -cuffPairing F m x v w) :
    (fderiv ℝ (oriented_coords F ∘ m) x).det = liouville α := by
  let A := fderiv ℝ (oriented_coords F ∘ m) x
  have he : (standard d₀).compContinuousLinearMap A = α := by
    ext v
    let a := v 0
    let b := v 1
    rw [show v = ![a,b] by funext j; fin_cases j <;> rfl,hα]
    change standard d₀ (A ∘ ![a,b]) = _
    rw [show A ∘ ![a,b] = ![A a,A b] by funext j; fin_cases j <;> rfl,standard_eval,
      cuffPairing,← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have hd := h.differentiableAt one_ne_zero
    simp only [A,oriented_deriv F h,twist_first_even,twist_first_odd,
      cuff_derivative F m i hd,angle_coordinate F h,split_length,split_twist]
    ring
  rw [← he,liouville_pullback,liouville_standard,mul_one]

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
