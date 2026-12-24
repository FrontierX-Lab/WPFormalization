import Papers.WP.Proof.Coefficients.V5SublinearStableEnvelope.CompactScalars
import Papers.WP.Proof.RandomGeometry.GeneralPlanarDensitySeries
import Mathlib.Analysis.Calculus.MeanValue

noncomputable section
set_option autoImplicit false
namespace WP.V5.Stage1.SublinearEnvelope
open Set WP.Analysis WP.RandomGeometry WP.V5.Stage1.StableEnvelope
open scoped Topology

lemma planar_first_zero (P : PsiTheory) : markedF P 0 1 0 = 0 := by
  simpa [markedF,shifted,Stable] using congrArg Complex.re
    (PositiveConvolution.Phi_iteratedDeriv_zero P 0 1)

lemma planar_second_inverse (P : PsiTheory) (x : ℝ) (hx : x ∈ Ico 0 xCritical) :
    markedF P 0 2 x = inverseY x := by
  change (PositiveConvolution.planarInverse P (x:ℂ)).re = _
  rw [PositiveConvolution.planarInverse_ofReal P x hx,Complex.ofReal_re]

/-- The two literal unstable generating factors have the original x²/x orders,
with a single constant chosen before x. -/
theorem unstable_factor_bounds (P : PsiTheory) (y : ℝ) (hy : y ∈ Ico 0 xCritical) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x ∈ Icc 0 y,
      (0 ≤ markedF P 0 1 x ∧ markedF P 0 1 x ≤ C*x^2) ∧
      (0 ≤ markedF P 0 2 x ∧ markedF P 0 2 x ≤ C*x) := by
  obtain ⟨B,hB,hbounds⟩ := compact_scalar_bounds y hy
  let C := max B (max (generalPlanarTotalWeight P xCritical) 1)
  have hBC : B ≤ C := le_max_left _ _
  have hC : 1 ≤ C := hB.trans hBC
  have hBp : 0 < B := by linarith
  have hCp : 0 < C := by linarith
  have hGC : generalPlanarTotalWeight P xCritical ≤ C :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hx' (x : ℝ) (h : x ∈ Icc 0 y) : x ∈ Ico 0 xCritical := ⟨h.1,h.2.trans_lt hy.2⟩
  have hder (x : ℝ) (h : x ∈ Icc 0 y) :
      HasDerivWithinAt inverseY (a (inverseY x))⁻¹ (Icc 0 y) x :=
    (inverseY_hasDerivAt_interior x (hx' x h)).hasDerivWithinAt
  have hderBound (x : ℝ) (h : x ∈ Ico 0 y) : ‖(a (inverseY x))⁻¹‖ ≤ B := by
    have hyx := (inverseY_branch x (hx' x ⟨h.1,h.2.le⟩)).1
    have ha := a_pos _ hyx
    rw [Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ha)]
    exact (inv_le_comm₀ hBp ha).mp (hbounds x ⟨h.1,h.2.le⟩).1.1
  refine ⟨C,hC,?_⟩
  intro x hx
  have hi := (inverseY_branch x (hx' x hx)).1
  have hYbound := norm_image_sub_le_of_norm_deriv_le_segment' hder hderBound x hx
  rw [inverseY_zero_value,sub_zero,sub_zero,Real.norm_eq_abs,abs_of_nonneg hi.1] at hYbound
  have hsecond : 0 ≤ markedF P 0 2 x ∧ markedF P 0 2 x ≤ C*x := by
    rw [planar_second_inverse P x (hx' x hx)]
    exact ⟨hi.1,hYbound.trans (mul_le_mul_of_nonneg_right hBC hx.1)⟩
  refine ⟨?_,hsecond⟩
  by_cases he : x=0
  · simp only [he,planar_first_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,le_refl,and_self]
  · have hxp : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm he)
    have hxc : x ∈ Icc 0 xCritical := ⟨hx.1,(hx' x hx).2.le⟩
    have hG0 := general_planar_total_weight_nonneg P x hx.1
    have hG := (general_planar_total_weight_le_critical P x hxc).trans hGC
    have heq := (eq_div_iff (pow_ne_zero 2 he)).mp
      (general_planar_total_weight_eq_phi_first P x ⟨hxp,(hx' x hx).2⟩)
    have hm := mul_le_mul_of_nonneg_right hG (sq_nonneg x)
    have hn := mul_nonneg hG0 (sq_nonneg x)
    constructor <;> nlinarith

/-- Exact combined unstable cost, including zero exponents and x=0. -/
theorem unstable_product_bound (P : PsiTheory) (y : ℝ) (hy : y ∈ Ico 0 xCritical) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x ∈ Icc 0 y, ∀ u v : ℕ,
      markedF P 0 1 x^u * markedF P 0 2 x^v ≤ C^(u+v)*x^(2*u+v) := by
  obtain ⟨C,hC,hbound⟩ := unstable_factor_bounds P y hy
  refine ⟨C,hC,?_⟩
  intro x hx u v
  have hb := hbound x hx
  have hC0 : 0 ≤ C := le_trans zero_le_one hC
  calc
    _ ≤ (C*x^2)^u*(C*x)^v := mul_le_mul
      (pow_le_pow_left₀ hb.1.1 hb.1.2 _) (pow_le_pow_left₀ hb.2.1 hb.2.2 _)
      (pow_nonneg hb.2.1 _) (pow_nonneg (mul_nonneg hC0 (sq_nonneg x)) _)
    _ = _ := by simp only [mul_pow,pow_add,pow_mul];ring

end WP.V5.Stage1.SublinearEnvelope
