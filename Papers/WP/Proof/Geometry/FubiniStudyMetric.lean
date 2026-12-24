import Mathlib

/-! Concrete local Hermitian metric for the dual tautological line on P¹.
The inverse-chart fiber coordinate is c/z. These are actual formulas whose
compatibility is proved, not assumptions on an unspecified line bundle. -/
noncomputable section
namespace WP.Geometry.FubiniStudy

open Complex
open scoped ContDiff ComplexConjugate

def denominator (z : ℂ) : ℝ := 1+‖z‖^2

def frameWeight (z : ℂ) : ℝ := (denominator z)⁻¹

def frameNormSq (z c : ℂ) : ℝ := ‖c‖^2*frameWeight z

def framePairing (z u v : ℂ) : ℂ := conj u*v*(frameWeight z:ℂ)

lemma denominator_pos (z : ℂ) : 0<denominator z := by
  dsimp [denominator]
  positivity

lemma frameWeight_pos (z : ℂ) : 0<frameWeight z := inv_pos.mpr (denominator_pos z)

lemma frameNormSq_nonneg (z c : ℂ) : 0≤frameNormSq z c :=
  mul_nonneg (sq_nonneg _) (frameWeight_pos z).le

lemma frameNormSq_pos (z c : ℂ) (hc : c≠0) : 0<frameNormSq z c :=
  mul_pos (sq_pos_of_pos (norm_pos_iff.mpr hc)) (frameWeight_pos z)

lemma framePairing_self (z c : ℂ) : framePairing z c c=(frameNormSq z c:ℂ) := by
  simp only [framePairing,frameNormSq,Complex.ofReal_mul]
  rw [mul_comm (conj c) c,Complex.mul_conj']
  push_cast
  rfl

lemma framePairing_conj_symm (z u v : ℂ) : conj (framePairing z u v)=framePairing z v u := by
  simp only [framePairing,map_mul,starRingEnd_self_apply,Complex.conj_ofReal]
  ring

lemma framePairing_linear_right (z u v w : ℂ) (a b : ℂ) :
    framePairing z u (a*v+b*w)=a*framePairing z u v+b*framePairing z u w := by
  simp only [framePairing]
  ring

lemma frameWeight_inverse_chart (z : ℂ) (hz : z≠0) :
    frameWeight z⁻¹=‖z‖^2*frameWeight z := by
  have hn : ‖z‖≠0 := norm_ne_zero_iff.mpr hz
  simp only [frameWeight,denominator,norm_inv]
  field_simp
  ring

lemma frameNormSq_inverse_chart (z c : ℂ) (hz : z≠0) :
    frameNormSq z⁻¹ (c/z)=frameNormSq z c := by
  rw [frameNormSq,frameNormSq,frameWeight_inverse_chart z hz,norm_div,div_pow]
  have hn : ‖z‖≠0 := norm_ne_zero_iff.mpr hz
  field_simp

lemma framePairing_inverse_chart (z u v : ℂ) (hz : z≠0) :
    framePairing z⁻¹ (u/z) (v/z)=framePairing z u v := by
  rw [framePairing,framePairing,frameWeight_inverse_chart z hz]
  simp only [map_div₀,Complex.ofReal_mul,Complex.ofReal_pow]
  rw [←Complex.mul_conj' z]
  have hcz : conj z≠0 := by simpa using hz
  field_simp [hcz]

lemma frameWeight_contDiff : ContDiff ℝ ∞ frameWeight := by
  apply ContDiff.inv
  · exact contDiff_const.add (contDiff_norm_sq ℝ)
  · exact fun z => (denominator_pos z).ne'

lemma frameWeight_hasFDerivAt (z : ℂ) :
    HasFDerivAt frameWeight (-((denominator z)^2)⁻¹ • (2 • innerSL ℝ z)) z := by
  exact (hasDerivAt_inv (denominator_pos z).ne').comp_hasFDerivAt z
    ((hasStrictFDerivAt_norm_sq z).hasFDerivAt.const_add 1)

end WP.Geometry.FubiniStudy
