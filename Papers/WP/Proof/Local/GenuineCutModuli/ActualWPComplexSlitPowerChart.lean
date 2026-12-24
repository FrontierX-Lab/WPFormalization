import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Topology.OpenPartialHomeomorph.Composition

/-! Principal logarithm and an angular rescaling give an explicit
local homeomorphism of the actual slit coordinates. -/

noncomputable section

namespace WP.V5.GenuineChildCut

open Complex Set

private def angularStretch (k : ℝ) (hk : k ≠ 0) : ℂ ≃ₜ ℂ where
  toFun u := Complex.equivRealProdCLM.symm (u.re, k * u.im)
  invFun u := Complex.equivRealProdCLM.symm (u.re, k⁻¹ * u.im)
  left_inv u := by
    apply Complex.ext
    · simp only [Complex.equivRealProdCLM_symm_apply_re]
    · simp only [Complex.equivRealProdCLM_symm_apply_im, ← mul_assoc, inv_mul_cancel₀ hk, one_mul]
  right_inv u := by
    apply Complex.ext
    · simp only [Complex.equivRealProdCLM_symm_apply_re]
    · simp only [Complex.equivRealProdCLM_symm_apply_im, ← mul_assoc, mul_inv_cancel₀ hk, one_mul]
  continuous_toFun := Complex.equivRealProdCLM.symm.continuous.comp
    (Complex.continuous_re.prodMk (continuous_const.mul Complex.continuous_im))
  continuous_invFun := Complex.equivRealProdCLM.symm.continuous.comp
    (Complex.continuous_re.prodMk (continuous_const.mul Complex.continuous_im))

def actualWPComplexSlitPower (k : ℝ) (hk : k ≠ 0) : OpenPartialHomeomorph ℂ ℂ :=
  (Complex.expOpenPartialHomeomorph.symm.trans (angularStretch k hk).toOpenPartialHomeomorph).trans
    Complex.expOpenPartialHomeomorph

theorem actualWPComplexSlitPower_source (k : ℝ) (hk : 0 < k) (hk₁ : k ≤ 1) {u : ℂ}
    (hu : u ∈ slitPlane) : u ∈ (actualWPComplexSlitPower k hk.ne').source := by
  rw [actualWPComplexSlitPower,
    OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.trans_source,
    Homeomorph.toOpenPartialHomeomorph_source, preimage_univ, inter_univ]
  have ha : |Complex.arg u| < Real.pi := by
    have hLog : (Complex.log u).im ∈ Set.Ioo (-Real.pi) Real.pi :=
      Complex.expOpenPartialHomeomorph.symm.map_source hu
    apply abs_lt.mpr
    simpa only [Set.mem_Ioo, Complex.log_im] using hLog
  have h := (mul_le_of_le_one_left (abs_nonneg (Complex.arg u)) hk₁).trans_lt ha
  have h' : |k * Complex.arg u| < Real.pi := by
    rw [abs_mul, abs_of_nonneg hk.le]
    exact h
  refine ⟨hu, ?_⟩
  change (Complex.equivRealProdCLM.symm ((Complex.log u).re, k * (Complex.log u).im)).im ∈
    Set.Ioo (-Real.pi) Real.pi
  rw [Complex.equivRealProdCLM_symm_apply_im, Complex.log_im]
  exact abs_lt.mp h'

theorem actualWPComplexSlitPower_apply (k : ℝ) (hk : k ≠ 0) {u : ℂ} (hu : u ≠ 0) :
    actualWPComplexSlitPower k hk u =
      Complex.exp (((k * Complex.arg u : ℝ) : ℂ) * Complex.I) * (‖u‖ : ℂ) := by
  rw [actualWPComplexSlitPower,
    OpenPartialHomeomorph.trans_apply, OpenPartialHomeomorph.trans_apply]
  change Complex.exp
    (Complex.equivRealProdCLM.symm ((Complex.log u).re, k * (Complex.log u).im)) = _
  rw [Complex.equivRealProdCLM_symm_apply, Complex.log_re, Complex.log_im, Complex.exp_add,
    ← Complex.ofReal_exp, Real.exp_log (norm_pos_iff.mpr hu), mul_comm]

end WP.V5.GenuineChildCut
