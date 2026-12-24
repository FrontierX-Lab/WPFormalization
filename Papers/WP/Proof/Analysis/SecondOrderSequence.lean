import Mathlib

/-! Second-order asymptotic jets on arbitrary divergent positive scales.
These are derived limits, with multiplication and finite scale translation. -/
noncomputable section
namespace WP.Analysis
open Filter
open scoped Topology

def SecondOrderSequence (h F : ℕ → ℝ) (a b : ℝ) : Prop :=
  Tendsto (fun n => (h n)^2*(F n-1-a/h n)) atTop (𝓝 b)

lemma SecondOrderSequence.of_remainder {h F : ℕ → ℝ} {a b C : ℝ}
    (hs : Tendsto h atTop atTop)
    (he : ∀ᶠ n in atTop, |F n-(1+a/h n+b/(h n)^2)|≤C/(h n)^3) :
    SecondOrderSequence h F a b := by
  have hz : Tendsto (fun n => C/h n) atTop (𝓝 0) := by
    simpa only [Function.comp_def,div_eq_mul_inv,mul_zero] using
      (tendsto_inv_atTop_zero.comp hs).const_mul C
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    ((he.and (hs.eventually (eventually_gt_atTop 0))).and (hz.eventually (gt_mem_nhds hε)))
  refine ⟨N,?_⟩
  intro n hn
  obtain ⟨⟨herr,hpos⟩,hsmall⟩ := hN n hn
  rw [Real.dist_eq]
  calc
    _ = |(h n)^2*(F n-(1+a/h n+b/(h n)^2))| := by
      congr 1
      field_simp
      ring
    _ = (h n)^2*|F n-(1+a/h n+b/(h n)^2)| := by
      rw [abs_mul,abs_of_nonneg (sq_nonneg (h n))]
    _ ≤ (h n)^2*(C/(h n)^3) := mul_le_mul_of_nonneg_left herr (sq_nonneg _)
    _ = C/h n := by field_simp
    _ < ε := hsmall

lemma SecondOrderSequence.first_limit {h F : ℕ → ℝ} {a b : ℝ}
    (hs : Tendsto h atTop atTop) (hf : SecondOrderSequence h F a b) :
    Tendsto (fun n => h n*(F n-1)) atTop (𝓝 a) := by
  have hi : Tendsto (fun n => (h n)⁻¹) atTop (𝓝 0) := by
    simpa only [Function.comp_def] using tendsto_inv_atTop_zero.comp hs
  have ht := (hf.mul hi).const_add a
  simp only [mul_zero,add_zero] at ht
  apply ht.congr'
  filter_upwards [hs.eventually (eventually_gt_atTop 0)] with n hn
  field_simp
  ring

lemma SecondOrderSequence.tendsto {h F : ℕ → ℝ} {a b : ℝ}
    (hs : Tendsto h atTop atTop) (hf : SecondOrderSequence h F a b) :
    Tendsto F atTop (𝓝 1) := by
  have hi : Tendsto (fun n => (h n)⁻¹) atTop (𝓝 0) := by
    simpa only [Function.comp_def] using tendsto_inv_atTop_zero.comp hs
  have ht := ((hf.first_limit hs).mul hi).const_add 1
  simp only [mul_zero,add_zero] at ht
  apply ht.congr'
  filter_upwards [hs.eventually (eventually_gt_atTop 0)] with n hn
  field_simp
  ring

lemma SecondOrderSequence.mul {h F G : ℕ → ℝ} {a b c d : ℝ}
    (hs : Tendsto h atTop atTop) (hf : SecondOrderSequence h F a b)
    (hg : SecondOrderSequence h G c d) :
    SecondOrderSequence h (fun n => F n*G n) (a+c) (b+d+a*c) := by
  have ht := (hf.add hg).add ((hf.first_limit hs).mul (hg.first_limit hs))
  apply ht.congr'
  filter_upwards [hs.eventually (eventually_gt_atTop 0)] with n hn
  field_simp
  ring

lemma SecondOrderSequence.shift {h F : ℕ → ℝ} {a b s : ℝ}
    (hs : Tendsto h atTop atTop)
    (hf : SecondOrderSequence (fun n => h n-s) F a b) :
    SecondOrderSequence h F a (b+s*a) := by
  have hc : Tendsto (fun n => h n-s) atTop atTop := by
    simpa only [sub_eq_add_neg] using hs.atTop_add
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => -s) atTop (𝓝 (-s)))
  have hi : Tendsto (fun n => (h n-s)⁻¹) atTop (𝓝 0) := by
    simpa only [Function.comp_def] using tendsto_inv_atTop_zero.comp hc
  have hr : Tendsto (fun n => h n/(h n-s)) atTop (𝓝 1) := by
    have ht := (hi.const_mul s).const_add 1
    simp only [mul_zero,add_zero] at ht
    apply ht.congr'
    filter_upwards [hc.eventually (eventually_gt_atTop 0)] with n hn
    field_simp
    ring
  have ht := ((hr.pow 2).mul hf).add (hr.const_mul (s*a))
  simp only [one_pow,one_mul,mul_one] at ht
  apply ht.congr'
  filter_upwards [hs.eventually (eventually_gt_atTop 0),
    hc.eventually (eventually_gt_atTop 0)] with n hn hc'
  field_simp
  ring

lemma SecondOrderSequence.unique {h F : ℕ → ℝ} {a b c d : ℝ}
    (hs : Tendsto h atTop atTop) (hf : SecondOrderSequence h F a b)
    (hg : SecondOrderSequence h F c d) : a=c ∧ b=d := by
  have ha := tendsto_nhds_unique (hf.first_limit hs) (hg.first_limit hs)
  subst c
  exact ⟨rfl,tendsto_nhds_unique hf hg⟩

lemma first_scaled_limit_mul {h F G : ℕ → ℝ} {a b : ℝ}
    (hf : Tendsto (fun n => h n*(F n-1)) atTop (𝓝 a))
    (hg : Tendsto (fun n => h n*(G n-1)) atTop (𝓝 b))
    (hG : Tendsto G atTop (𝓝 1)) :
    Tendsto (fun n => h n*(F n*G n-1)) atTop (𝓝 (a+b)) := by
  have ht := (hf.mul hG).add hg
  simp only [mul_one] at ht
  convert ht using 1
  funext n
  ring

lemma sqrt_scale_ratio_limits {h : ℕ → ℝ} (hs : Tendsto h atTop atTop) :
    Tendsto (fun n => Real.sqrt (h n/(h n+1))) atTop (𝓝 1) ∧
      Tendsto (fun n => h n*(Real.sqrt (h n/(h n+1))-1)) atTop (𝓝 (-1/2)) := by
  have hc : Tendsto (fun n => h n+1) atTop atTop := hs.atTop_add tendsto_const_nhds
  have hi : Tendsto (fun n => (h n+1)⁻¹) atTop (𝓝 0) := by
    simpa only [Function.comp_def] using tendsto_inv_atTop_zero.comp hc
  have hr : Tendsto (fun n => h n/(h n+1)) atTop (𝓝 1) := by
    have ht := hi.const_sub 1
    simp only [sub_zero] at ht
    apply ht.congr'
    filter_upwards [hs.eventually (eventually_gt_atTop 0)] with n hn
    have hd : h n+1≠0 := by positivity
    field_simp
    ring
  have ht : Tendsto (fun n => Real.sqrt (h n/(h n+1))) atTop (𝓝 1) := by
    simpa only [Real.sqrt_one] using hr.sqrt
  refine ⟨ht,?_⟩
  have hz := hr.neg.div (ht.add_const 1) (by norm_num : (1:ℝ)+1≠0)
  norm_num only [show (1:ℝ)+1=2 by norm_num] at hz
  simp only [neg_div]
  apply hz.congr'
  filter_upwards [hs.eventually (eventually_gt_atTop 0)] with n hn
  let x := Real.sqrt (h n/(h n+1))
  have hsq : x^2=h n/(h n+1) := Real.sq_sqrt (by positivity)
  have hx : x+1≠0 := by dsimp[x]; positivity
  have hd : h n+1≠0 := by positivity
  have hid : (h n+1)*(x-1)*(x+1)= -1 := by
    have he := (eq_div_iff hd).mp hsq
    nlinarith
  change -(h n/(h n+1))/(x+1)=h n*(x-1)
  field_simp
  linear_combination -hid

/-- A genuine finite shift of the sequence determines its first coefficient
from the second coefficient of its multiplicative difference. -/
lemma first_coefficient_of_shift_product {h F D : ℕ → ℝ} {u : ℕ → ℕ}
    {a b c d s : ℝ} (hs : Tendsto h atTop atTop) (hu : Tendsto u atTop atTop)
    (hf : SecondOrderSequence h F a b) (hd : SecondOrderSequence h D c d)
    (hscale : ∀ᶠ n in atTop, h (u n)=h n-s)
    (heq : ∀ᶠ n in atTop, F (u n)=F n*D n) : c=0 ∧ d=s*a := by
  have hsub : SecondOrderSequence (fun n => h n-s) (fun n => F (u n)) a b := by
    have ht := hf.comp hu
    apply ht.congr'
    filter_upwards [hscale] with n hn
    simp only [Function.comp_def,hn]
  have hleft := hsub.shift hs
  have hright : SecondOrderSequence h (fun n => F (u n)) (a+c) (b+d+a*c) := by
    apply (hf.mul hs hd).congr'
    filter_upwards [heq] with n hn
    rw [hn]
  have he := hleft.unique hs hright
  constructor
  · linarith [he.1]
  · have hc : c=0 := by linarith [he.1]
    rw [hc,mul_zero,add_zero] at he
    linarith [he.2]

lemma secondOrderSequence_sqrt_one_sub_two {h : ℕ → ℝ}
    (hs : Tendsto h atTop atTop) :
    SecondOrderSequence h (fun n => Real.sqrt (1-2/h n)) (-1) (-1/2) := by
  have hi : Tendsto (fun n => (h n)⁻¹) atTop (𝓝 0) := by
    simpa only [Function.comp_def] using tendsto_inv_atTop_zero.comp hs
  have ht : Tendsto (fun n => Real.sqrt (1-2/h n)) atTop (𝓝 1) := by
    simpa only [div_eq_mul_inv,mul_zero,sub_zero,Real.sqrt_one] using
      ((hi.const_mul 2).const_sub 1).sqrt
  have hz : Tendsto (fun n => -2/(Real.sqrt (1-2/h n)+1)^2) atTop (𝓝 (-1/2)) := by
    convert tendsto_const_nhds.div ((ht.add_const 1).pow 2) (by norm_num) using 1
    norm_num
  apply hz.congr'
  filter_upwards [hs.eventually (eventually_gt_atTop 2)] with n hn
  have hp : 0<h n := by linarith
  have he : 0≤1-2/h n := by have := (div_lt_one hp).mpr hn; linarith
  let x := Real.sqrt (1-2/h n)
  have hsq : x^2=1-2/h n := Real.sq_sqrt he
  have hd : x+1≠0 := by dsimp[x]; positivity
  have hid : h n*(x-1)*(x+1)= -2 := by
    have hsq' := (eq_div_iff hp.ne').mp (show x^2=(h n-2)/h n by
      rw [hsq]; field_simp)
    nlinarith
  change -2/(x+1)^2=(h n)^2*(x-1-(-1)/h n)
  field_simp
  linear_combination -(h n*(x+1)+1)*hid

end WP.Analysis
