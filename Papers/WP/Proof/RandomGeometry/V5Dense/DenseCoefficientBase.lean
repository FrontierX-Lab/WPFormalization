import Papers.WP.Proof.RandomGeometry.V5Dense.DenseMomentTwo
import Papers.WP.Proof.RandomGeometry.GeneralPlanarStarPrefactor

noncomputable section
set_option autoImplicit false
namespace WP.V5.DenseCapCount
open WP.RandomGeometry WP.V5.DenseGeometry Set

/-- Exact source f_{m-k+1}/(x^(k-1) f_m), m=n-1. This is
an actual coefficient ratio, not the model mean or an assumed limit. -/
def coefficientShiftRatio (P : PsiTheory) (g n k : ℕ) : ℝ :=
  realCoeff (iteratedDeriv 1 (Phi P g)) (n-k) /
    (primitiveSaddleX g n ^ (k-1) * realCoeff (iteratedDeriv 1 (Phi P g)) (n-1))

/-- Actual saddle, epsilon, Q, M2 and S positivity, before any asymptotic
hypothesis. These are the exact integer-saddle source functions. -/
theorem dense_parameters_positive (P : PsiTheory) (g n : ℕ) (hg : 1 ≤ g) (hn : 2 ≤ n) :
    primitiveSaddleX g n ∈ Ioo (0 : ℝ) xCritical ∧
    0 < denseEpsilon g n ∧ 0 < denseQ g n ∧
    0 < areaMoment P 2 (primitiveSaddleX g n) ∧ 0 < denseS P g n := by
  have hx := general_planar_saddle_mem g n hg hn
  have hxc : 0 < xCritical := Analysis.xCritical_pos_parameter
  have he : 0 < denseEpsilon g n := by
    unfold denseEpsilon
    exact sub_pos.mpr ((div_lt_one hxc).mpr hx.2)
  have hq : 0 < denseQ g n := by
    unfold denseQ primitivePlanarEffectiveScale
    have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    exact div_pos (mul_pos hn' hx.1) (by positivity)
  have hm : 0 < areaMoment P 2 (primitiveSaddleX g n) :=
    lt_of_lt_of_le (by norm_num) (areaMoment_two_ge_one P _ ⟨hx.1.le,hx.2⟩)
  exact ⟨hx,he,hq,hm,Real.sqrt_pos.mpr (mul_pos hq hm)⟩


end WP.V5.DenseCapCount
