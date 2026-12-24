import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Moments.SubGaussian

/-! The finite binomial concentration used by the original detector.
The only probabilistic input is Mathlib's scalar Hoeffding lemma. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Spectral.ActualTraceReview

open Set Finset MeasureTheory ProbabilityTheory Real
open scoped NNReal

/-- The original binomial weight, in its real normalization. -/
def binomialWeight (q : ℝ) (N j : ℕ) : ℝ :=
  (N.choose j : ℝ) * q^j * (1-q)^(N-j)

lemma binomialWeight_nonneg (q : ℝ) (hq : q ∈ Set.Icc 0 1) (N j : ℕ) :
    0 ≤ binomialWeight q N j := by
  unfold binomialWeight
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hq.1 _))
    (pow_nonneg (sub_nonneg.mpr hq.2) _)

private theorem bernoulli_centered_mgf (q : ℝ) (hq : q ∈ Set.Icc 0 1) (t : ℝ) :
    q*exp (t*(1-q))+(1-q)*exp (t*(-q)) ≤ exp (t^2/8) := by
  let p : unitInterval := ⟨q,hq⟩
  let μ := bernoulliMeasure (1 : unitInterval) 0 p
  let X : unitInterval → ℝ := fun z => z.val-q
  have hm : AEMeasurable X μ := (measurable_subtype_coe.sub measurable_const).aemeasurable
  have hb : ∀ᵐ z ∂μ, X z ∈ Set.Icc (-q) (1-q) := by
    apply ae_of_all
    intro z
    exact ⟨by dsimp only [X]; linarith [z.property.1],
      by dsimp only [X]; linarith [z.property.2]⟩
  have hMean : (∫ z, X z ∂μ) = 0 := by
    dsimp only [μ]
    rw [integral_bernoulliMeasure]
    change q*(1-q)+(1-q)*(0-q) = 0
    ring
  have h := (hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero hm hb hMean).mgf_le t
  unfold mgf at h
  dsimp only [μ] at h
  rw [integral_bernoulliMeasure] at h
  change q*exp (t*(1-q))+(1-q)*exp (t*(0-q)) ≤ _ at h
  rw [zero_sub,show 1-q-(-q)=1 by ring] at h
  norm_num at h
  rw [show t*(-q)=-(t*q) by ring,show t^2/8=(1/4:ℝ)*t^2/2 by ring]
  exact h

private theorem binomial_tilt_identity (q : ℝ) (N : ℕ) (t : ℝ) :
    (∑ j ∈ range (N+1), binomialWeight q N j * exp (t*((j:ℝ)-(N:ℝ)*q))) =
      (q*exp (t*(1-q))+(1-q)*exp (t*(-q)))^N := by
  rw [add_pow]
  apply sum_congr rfl
  intro j hj
  have hJ : j ≤ N := Nat.le_of_lt_succ (mem_range.mp hj)
  have hExp : (j:ℝ)*(t*(1-q))+((N-j:ℕ):ℝ)*(t*(-q)) =
      t*((j:ℝ)-(N:ℝ)*q) := by
    rw [Nat.cast_sub hJ]
    ring
  rw [mul_pow,mul_pow,← Real.exp_nat_mul,← Real.exp_nat_mul,← hExp,exp_add]
  unfold binomialWeight
  ring

lemma binomialWeight_sum_range (q : ℝ) (N : ℕ) :
    ∑ j ∈ range (N+1), binomialWeight q N j = 1 := by
  simpa only [zero_mul,exp_zero,mul_one,add_sub_cancel,one_pow] using
    (binomial_tilt_identity q N 0)

private theorem binomial_exponential_bound (q : ℝ) (hq : q ∈ Set.Icc 0 1)
    (N : ℕ) (s : Finset ℕ) (hs : s ⊆ range (N+1)) (t b : ℝ)
    (hThreshold : ∀ j ∈ s, b ≤ t*((j:ℝ)-(N:ℝ)*q)) :
    (∑ j ∈ s, binomialWeight q N j) ≤ exp ((N:ℝ)*t^2/8-b) := by
  have hPos : 0 ≤ q*exp (t*(1-q))+(1-q)*exp (t*(-q)) :=
    add_nonneg (mul_nonneg hq.1 (exp_pos _).le)
      (mul_nonneg (sub_nonneg.mpr hq.2) (exp_pos _).le)
  have hMgf := pow_le_pow_left₀ hPos (bernoulli_centered_mgf q hq t) N
  rw [← binomial_tilt_identity,← Real.exp_nat_mul] at hMgf
  have hAll : (∑ j ∈ range (N+1), binomialWeight q N j * exp (t*((j:ℝ)-(N:ℝ)*q))) ≤
      exp ((N:ℝ)*t^2/8) := by
    convert hMgf using 2; ring
  have hBound : (∑ j ∈ s, binomialWeight q N j) * exp b ≤ exp ((N:ℝ)*t^2/8) := by
    rw [sum_mul]
    apply le_trans _ hAll
    refine (sum_le_sum (fun j hj => mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (hThreshold j hj)) (binomialWeight_nonneg q hq N j))).trans ?_
    exact sum_le_sum_of_subset_of_nonneg hs (fun j _ _ =>
      mul_nonneg (binomialWeight_nonneg q hq N j) (exp_pos _).le)
  rw [exp_sub]
  exact (le_div_iff₀ (exp_pos _)).mpr hBound

/-- The exact upper-tail Hoeffding exponent for the finite binomial weights. -/
theorem binomialWeight_upper_tail (q : ℝ) (hq : q ∈ Set.Icc 0 1)
    (N : ℕ) (s : Finset ℕ) (hs : s ⊆ range (N+1)) (d : ℝ) (hd : 0 ≤ d)
    (hThreshold : ∀ j ∈ s, (N:ℝ)*(q+d) ≤ j) :
    (∑ j ∈ s, binomialWeight q N j) ≤ exp (-2*(N:ℝ)*d^2) := by
  have h := binomial_exponential_bound q hq N s hs (4*d) (4*d*((N:ℝ)*d))
    (fun j hj => mul_le_mul_of_nonneg_left (by linarith [hThreshold j hj]) (by positivity))
  convert h using 2; ring

/-- The exact lower-tail Hoeffding exponent for the finite binomial weights. -/
theorem binomialWeight_lower_tail (q : ℝ) (hq : q ∈ Set.Icc 0 1)
    (N : ℕ) (s : Finset ℕ) (hs : s ⊆ range (N+1)) (d : ℝ) (hd : 0 ≤ d)
    (hThreshold : ∀ j ∈ s, (j:ℝ) ≤ (N:ℝ)*(q-d)) :
    (∑ j ∈ s, binomialWeight q N j) ≤ exp (-2*(N:ℝ)*d^2) := by
  have h := binomial_exponential_bound q hq N s hs (-4*d) (4*d*((N:ℝ)*d))
    (fun j hj => by
      have h' := mul_le_mul_of_nonneg_left
        (show (N:ℝ)*d ≤ (N:ℝ)*q-j by linarith [hThreshold j hj])
        (show 0 ≤ (4:ℝ)*d by positivity)
      convert h' using 1; ring)
  convert h using 2; ring

end WP.V5.Spectral.ActualTraceReview
