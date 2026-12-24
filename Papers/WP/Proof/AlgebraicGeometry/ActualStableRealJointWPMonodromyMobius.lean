import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPMonodromyPosition

/-! Möbius covariance of the two complex rows, including the derivative phase. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter WP.Geometry.Cohomology
open scoped Topology ContDiff ENNReal MatrixGroups

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WP.V5.Local.ConformalWitness.ScreenedFiniteCap WPSource

namespace Physical.Holonomy.Goldman.Periods.Reflection

open Pieces Pieces.Moving.FibreIntegral Physical.Liouville BorderedWP Origin
open scoped Matrix.Norms.Elementwise


open WP.V5.Local.BorderedWP.TraceCoordinates
open WP.V5.Spectral.FilledWeightCocycle WP.V5.Local.ConformalWitness.CuspPuncturedDisk
open scoped UpperHalfPlane
local notation "SL₂" => SL(2, ℝ)

def rowFactor (A : SL₂) (z : ℂ) := (A 1 0 : ℂ) * z + A 1 1

theorem rowFactor_ne (A : SL₂) {z : ℂ} (hy : 0 < z.im) : rowFactor A z ≠ 0 :=
  UpperHalfPlane.denom_ne_zero (Matrix.SpecialLinearGroup.mapGL ℝ A) ⟨z, hy⟩

theorem rowFactor_apply (A : SL₂) {z : ℂ} (hy : 0 < z.im) :
    mobiusComplex A z * rowFactor A z = (A 0 0 : ℂ) * z + A 0 1 := by
  let w : ℍ := ⟨z, hy⟩
  have he : mobiusComplex A z = ↑(A • w) := by
    change mobiusComplex A w = _
    rw [mobiusComplex, UpperHalfPlane.ofComplex_apply]
  rw [he, UpperHalfPlane.coe_specialLinearGroup_apply]
  exact div_mul_cancel₀ _ (rowFactor_ne A hy)

theorem rowFactor_deriv (A : SL₂) {z : ℂ} (hy : 0 < z.im) :
    deriv (mobiusComplex A) z = 1 / rowFactor A z ^ 2 := by
  let g := Matrix.SpecialLinearGroup.mapGL ℝ A
  have hd := UpperHalfPlane.deriv_smul (g := g) (by simp [g]) (⟨z, hy⟩ : ℍ)
  have hdet : g.val.det = 1 := by simp [g]
  rw [hdet, Complex.ofReal_one] at hd
  exact hd

theorem rowFactor_ratio (A : SL₂) {z c : ℂ} (hy : 0 < z.im) :
    ‖deriv (mobiusComplex A) z * c‖ / (mobiusComplex A z).im = ‖c‖ / z.im := by
  have ht : 0 < (mobiusComplex A z).im :=
    (A • UpperHalfPlane.ofComplex z : ℍ).im_pos
  have he := (mobius_derivative A hy).2
  rw [Complex.normSq_eq_norm_sq] at he
  have hn : ‖deriv (mobiusComplex A) z‖ / (mobiusComplex A z).im = 1 / z.im := by
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [div_pow, div_pow, one_pow, he, one_div, div_eq_inv_mul]
  rw [norm_mul, mul_comm, mul_div_assoc, hn, mul_one_div]


end Physical.Holonomy.Goldman.Periods.Reflection

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
