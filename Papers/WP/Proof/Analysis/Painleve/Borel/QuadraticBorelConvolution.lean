import Papers.WP.Proof.Analysis.Painleve.Borel.BorelConvolution

noncomputable section
namespace WP.Analysis.PainleveBorel
open MeasureTheory Set Filter
open scoped Topology

lemma H_term_norm_le (p : ℂ) (n : ℕ) :
    ‖(coefficient n:ℂ)*p^n‖ ≤ (‖p‖)^n := by
  rw [norm_mul, norm_pow]
  simpa using mul_le_mul_of_nonneg_right (coefficient_complex_norm_le_one n) (by positivity : 0≤‖p‖^n)

lemma segmentConvolution_hasSum {p : ℂ} (hp : ‖p‖ < 1) :
    HasSum (fun n : ℕ =>
      (∑ j ∈ Finset.range (n+1), (coefficient j:ℂ)*(coefficient (n-j):ℂ)*
        (betaWeight n j:ℂ))*p^(n+1))
      (segmentConvolution H H p) := by
  let F : ℕ → ℝ → ℂ := fun n t => ∑ j ∈ Finset.range (n+1),
    ((coefficient j:ℂ)*((t:ℂ)*p)^j)*
      ((coefficient (n-j):ℂ)*((1-(t:ℂ))*p)^(n-j))
  have hq : ‖p‖ < 1 := by linarith
  have hqnorm : ‖‖p‖‖ < 1 := by simpa [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0≤‖p‖)] using hq
  have hb : Summable (fun n : ℕ => ((n:ℝ)+1)*(‖p‖)^n) := by
    have h1 := summable_pow_mul_geometric_of_norm_lt_one 1 hqnorm
    have h2 := summable_geometric_of_lt_one (by positivity : 0≤‖p‖) hq
    simpa only [pow_one, add_mul, one_mul] using h1.add h2
  have hnorm (n : ℕ) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      ‖F n t‖ ≤ ((n:ℝ)+1)*(‖p‖)^n := by
    have ht1 : 1-t ∈ Icc (0:ℝ) 1 := by constructor <;> linarith [ht.1, ht.2]
    have hb1 : ‖(1-(t:ℂ))*p‖ ≤ ‖p‖ := by
      simpa only [Complex.ofReal_sub, Complex.ofReal_one] using norm_segment_scale_le p ht1
    calc
      _ ≤ ∑ j ∈ Finset.range (n+1),
          ‖((coefficient j:ℂ)*((t:ℂ)*p)^j)*
            ((coefficient (n-j):ℂ)*((1-(t:ℂ))*p)^(n-j))‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.range (n+1), (‖p‖)^n := by
        apply Finset.sum_le_sum
        intro j hj
        have hjn : j≤n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
        rw [norm_mul]
        calc
          _ ≤ (‖p‖)^j*(‖p‖)^(n-j) :=
            mul_le_mul ((H_term_norm_le _ _).trans
              (pow_le_pow_left₀ (by positivity) (by nlinarith [norm_segment_scale_le p ht]) _))
              ((H_term_norm_le _ _).trans
              (pow_le_pow_left₀ (by positivity) (by nlinarith [hb1]) _))
              (by positivity) (by positivity)
          _ = _ := by rw [← pow_add, Nat.add_sub_of_le hjn]
      _ = _ := by simp
  have hs (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      HasSum (fun n => F n t) (H ((t:ℂ)*p)*H ((1-(t:ℂ))*p)) := by
    have ht1 : 1-t ∈ Icc (0:ℝ) 1 := by constructor <;> linarith [ht.1, ht.2]
    have hp1 : ‖(t:ℂ)*p‖ < 1 := (norm_segment_scale_le p ht).trans_lt hp
    have hp2 : ‖(1-(t:ℂ))*p‖ < 1 := by
      simpa only [Complex.ofReal_sub, Complex.ofReal_one] using (norm_segment_scale_le p ht1).trans_lt hp
    have he := hasSum_sum_range_mul_of_summable_norm (H_summable_norm hp1) (H_summable_norm hp2)
    simpa only [← H_eq_tsum] using he
  have hi := interval_hasSum_of_constant_majorant F _ _ hb (fun n => by dsimp [F]; fun_prop)
    hnorm hs
  have hterm (n : ℕ) : (∫ t : ℝ in (0)..1, F n t) =
      (∑ j ∈ Finset.range (n+1), (coefficient j:ℂ)*(coefficient (n-j):ℂ)*
        (betaWeight n j:ℂ))*p^n := by
    dsimp only [F]
    rw [intervalIntegral.integral_finsetSum]
    · rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j hj
      have hjn : j≤n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      have he : (fun t : ℝ => ((coefficient j:ℂ)*((t:ℂ)*p)^j)*
          ((coefficient (n-j):ℂ)*((1-(t:ℂ))*p)^(n-j))) =
          fun t : ℝ => ((coefficient j:ℂ)*(coefficient (n-j):ℂ)*p^n)*
            ((t:ℂ)^j*(1-(t:ℂ))^(n-j)) := by
        funext t
        rw [mul_pow, mul_pow]
        have hpow : p^j*p^(n-j)=p^n := by rw [← pow_add, Nat.add_sub_of_le hjn]
        calc
          _ = ((coefficient j:ℂ)*(coefficient (n-j):ℂ)*(p^j*p^(n-j)))*
            ((t:ℂ)^j*(1-(t:ℂ))^(n-j)) := by ring
          _ = _ := by rw [hpow]
      rw [he, intervalIntegral.integral_const_mul, integral_betaWeight n j hjn]
      ring
    · intro j hj
      exact Continuous.intervalIntegrable (by fun_prop) _ _
  have hi' := hi.mul_left p
  change HasSum (fun n => p*(∫ t : ℝ in (0)..1, F n t)) (segmentConvolution H H p) at hi'
  convert hi' using 1
  funext n
  rw [hterm, pow_succ]
  ring

end WP.Analysis.PainleveBorel
