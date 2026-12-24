import Papers.WP.Proof.Spectral.Funnel.ZetaAnalysis.Objects
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency.types false
namespace WP.V5.Spectral.ModelZeta
open Complex Set Filter

lemma rightHalfPlane_isOpen (sigma : ℝ) : IsOpen (rightHalfPlane sigma) :=
  isOpen_lt continuous_const Complex.continuous_re

lemma waist_exponential_norm (s : ℝ) (j : ℕ) (z : ℂ) :
    ‖Complex.exp (-((z+(j:ℂ))*(s:ℂ)))‖=Real.exp (-(z.re+(j:ℝ))*s) := by
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.mul_re]
  ring

lemma waist_exponential_norm_le (s : ℝ) (hs : 0<s) (j : ℕ) (z : ℂ)
    (hz : z∈rightHalfPlane 0) :
    ‖Complex.exp (-((z+(j:ℂ))*(s:ℂ)))‖≤(Real.exp (-s))^j := by
  rw [waist_exponential_norm]
  have he : -(z.re+(j:ℝ))*s= -z.re*s+(j:ℝ)*(-s) := by ring
  rw [he,Real.exp_add,Real.exp_nat_mul]
  have hx : Real.exp (-z.re*s)≤1 := Real.exp_le_one_iff.mpr (by
    have h : 0<z.re := hz
    nlinarith)
  exact mul_le_of_le_one_left (by positivity) hx

lemma waist_base_factor_ne_zero (s : ℝ) (hs : 0<s) (j : ℕ) (z : ℂ)
    (hz : z∈rightHalfPlane 0) : waistBaseFactor s j z≠0 := by
  have hnorm : ‖Complex.exp (-((z+(j:ℂ))*(s:ℂ)))‖<1 := by
    rw [waist_exponential_norm]
    apply Real.exp_lt_one_iff.mpr
    have h : 0<z.re := hz
    have hj : 0≤(j:ℝ) := Nat.cast_nonneg j
    nlinarith
  unfold waistBaseFactor
  apply sub_ne_zero.mpr
  intro he
  exact hnorm.ne (by rw [←he,norm_one])

lemma waist_exponential_summable (s : ℝ) (hs : 0<s) (z : ℂ)
    (hz : z∈rightHalfPlane 0) : Summable (fun j:ℕ=>Complex.exp (-((z+(j:ℂ))*(s:ℂ)))) := by
  have hr : Real.exp (-s)<1 := Real.exp_lt_one_iff.mpr (by linarith)
  exact (summable_geometric_of_lt_one (Real.exp_pos _).le hr).of_norm_bounded
    (fun j=>waist_exponential_norm_le s hs j z hz)

lemma waist_base_multipliable (s : ℝ) (hs : 0<s) (z : ℂ)
    (hz : z∈rightHalfPlane 0) : Multipliable (fun j:ℕ=>waistBaseFactor s j z) := by
  simpa only [waistBaseFactor,sub_eq_add_neg] using
    multipliable_one_add_of_summable (waist_exponential_summable s hs z hz).neg.norm

lemma waist_base_ne_zero (s : ℝ) (hs : 0<s) (z : ℂ)
    (hz : z∈rightHalfPlane 0) : waistBaseProduct s z≠0 := by
  unfold waistBaseProduct
  apply tprod_one_add_ne_zero_of_summable (f:=fun j:ℕ=>-Complex.exp (-((z+(j:ℂ))*(s:ℂ))))
  · intro j
    simpa only [waistBaseFactor,←sub_eq_add_neg] using waist_base_factor_ne_zero s hs j z hz
  · exact (waist_exponential_summable s hs z hz).neg.norm

lemma waist_factor_eq_square (s : ℝ) (hs : 0<s) (z : ℂ)
    (hz : z∈rightHalfPlane 0) : waistFactor s z=(waistBaseProduct s z)^2 :=
  (waist_base_multipliable s hs z hz).tprod_pow 2

lemma waist_factor_ne_zero (s : ℝ) (hs : 0<s) (z : ℂ)
    (hz : z∈rightHalfPlane 0) : waistFactor s z≠0 := by
  rw [waist_factor_eq_square s hs z hz]
  exact pow_ne_zero 2 (waist_base_ne_zero s hs z hz)

lemma waist_base_locally_uniform (s : ℝ) (hs : 0<s) :
    MultipliableLocallyUniformlyOn (waistBaseFactor s) (rightHalfPlane 0) := by
  have hr : Real.exp (-s)<1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hsum := summable_geometric_of_lt_one (Real.exp_pos (-s)).le hr
  have h := Summable.multipliableLocallyUniformlyOn_nat_one_add
    (f:=fun j:ℕ=>fun z:ℂ=>-Complex.exp (-((z+(j:ℂ))*(s:ℂ))))
    (K:=rightHalfPlane 0) (rightHalfPlane_isOpen 0) hsum
    (Eventually.of_forall fun j z hz=>by
      rw [norm_neg]
      exact waist_exponential_norm_le s hs j z hz)
    (fun _=>by fun_prop)
  change MultipliableLocallyUniformlyOn
    (fun j:ℕ=>fun z:ℂ=>1-Complex.exp (-((z+(j:ℂ))*(s:ℂ)))) (rightHalfPlane 0)
  simpa only [sub_eq_add_neg] using h

lemma waist_base_differentiableOn (s : ℝ) (hs : 0<s) :
    DifferentiableOn ℂ (waistBaseProduct s) (rightHalfPlane 0) := by
  apply (waist_base_locally_uniform s hs).hasProdLocallyUniformlyOn.differentiableOn
    ?_ (rightHalfPlane_isOpen 0)
  exact Eventually.of_forall fun t=>by
    simpa only [Finset.prod_fn] using
      DifferentiableOn.finsetProd (s:=rightHalfPlane 0) (fun j _=>by unfold waistBaseFactor;fun_prop)

lemma waist_factor_differentiableOn (s : ℝ) (hs : 0<s) :
    DifferentiableOn ℂ (waistFactor s) (rightHalfPlane 0) :=
  ((waist_base_differentiableOn s hs).pow 2).congr
    (fun z hz=>waist_factor_eq_square s hs z hz)

end WP.V5.Spectral.ModelZeta
