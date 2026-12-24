import Papers.WP.Proof.Analysis.Painleve.Borel.NativeBorelGerm
import Papers.WP.Proof.Analysis.Painleve.Borel.BorelBetaIntegral

/-! Actual straight-line Borel integration and convolution of the convergent
canonical germ. Termwise integration is justified by geometric majorants. -/
noncomputable section
namespace WP.Analysis.PainleveBorel
open MeasureTheory Set Filter
open scoped Topology

lemma H_summable_norm {p : ℂ} (hp : ‖p‖ < 1) :
    Summable (fun n : ℕ => ‖(coefficient n:ℂ)*p^n‖) := by
  have hq : ‖p‖ < 1 := by linarith
  apply Summable.of_nonneg_of_le (fun n => norm_nonneg _)
    (fun n => ?_) (summable_geometric_of_lt_one (by positivity) hq)
  rw [norm_mul, norm_pow]
  simpa using mul_le_mul_of_nonneg_right (coefficient_complex_norm_le_one n) (by positivity : 0≤‖p‖^n)

lemma interval_hasSum_of_constant_majorant (F : ℕ → ℝ → ℂ) (f : ℝ → ℂ)
    (b : ℕ → ℝ) (hb : Summable b) (hcont : ∀ n, Continuous (F n))
    (hbound : ∀ n, ∀ t ∈ Icc (0:ℝ) 1, ‖F n t‖ ≤ b n)
    (hs : ∀ t ∈ Icc (0:ℝ) 1, HasSum (fun n => F n t) (f t)) :
    HasSum (fun n => ∫ t : ℝ in (0)..1, F n t) (∫ t : ℝ in (0)..1, f t) := by
  apply intervalIntegral.hasSum_integral_of_dominated_convergence (fun n _ => b n)
  · exact fun n => (hcont n).aestronglyMeasurable
  · intro n
    filter_upwards with t ht
    apply hbound n t
    simpa only [uIcc_of_le (by norm_num : (0:ℝ)≤1)] using uIoc_subset_uIcc ht
  · exact ae_of_all _ (fun _ _ => hb)
  · exact intervalIntegrable_const
  · filter_upwards with t ht
    apply hs t
    simpa only [uIcc_of_le (by norm_num : (0:ℝ)≤1)] using uIoc_subset_uIcc ht

lemma norm_segment_scale_le (p : ℂ) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    ‖(t:ℂ)*p‖ ≤ ‖p‖ := by
  rw [norm_mul, Complex.norm_of_nonneg ht.1]
  exact mul_le_of_le_one_left (norm_nonneg _) ht.2

def weightedPrimitive (p : ℂ) : ℂ :=
  p^2 * ∫ t : ℝ in (0)..1, (t:ℂ)*H ((t:ℂ)*p)

def segmentConvolution (f g : ℂ → ℂ) (p : ℂ) : ℂ :=
  p * ∫ t : ℝ in (0)..1, f ((t:ℂ)*p)*g ((1-(t:ℂ))*p)

lemma integral_complex_monomial (n : ℕ) :
    (∫ t : ℝ in (0)..1, (t:ℂ)^n) = 1/((n:ℂ)+1) := by
  have he := integral_beta_monomial n 0
  simp only [pow_zero, mul_one, Nat.add_zero, Nat.factorial_zero, Nat.cast_one] at he
  rw [he, Nat.factorial_succ]
  push_cast
  field_simp
  exact div_self (by exact_mod_cast Nat.factorial_ne_zero n)

lemma weightedPrimitive_hasSum {p : ℂ} (hp : ‖p‖ < 1) :
    HasSum (fun n : ℕ => (coefficient n:ℂ)*p^(n+2)/((n:ℂ)+2))
      (weightedPrimitive p) := by
  let F : ℕ → ℝ → ℂ := fun n t =>
    (t:ℂ)*((coefficient n:ℂ)*((t:ℂ)*p)^n)
  have hq : ‖p‖ < 1 := by linarith
  have hb : Summable (fun n : ℕ => (‖p‖)^n) :=
    summable_geometric_of_lt_one (by positivity) hq
  have hnorm (n : ℕ) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : ‖F n t‖ ≤ (‖p‖)^n := by
    dsimp [F]
    rw [norm_mul, Complex.norm_of_nonneg ht.1, norm_mul, norm_pow]
    calc
      _ ≤ 1*(1*‖p‖^n) := mul_le_mul ht.2
        (mul_le_mul (coefficient_complex_norm_le_one n)
          (pow_le_pow_left₀ (norm_nonneg _) (norm_segment_scale_le p ht) n)
          (by positivity) (by positivity)) (by positivity) (by positivity)
      _ = _ := by ring
  have hs (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      HasSum (fun n => F n t) ((t:ℂ)*H ((t:ℂ)*p)) :=
    (H_hasSum ((norm_segment_scale_le p ht).trans_lt hp)).mul_left (t:ℂ)
  have hi := interval_hasSum_of_constant_majorant F _ _ hb (fun n => by dsimp [F]; fun_prop)
    hnorm hs
  have hterm (n : ℕ) : (∫ t : ℝ in (0)..1, F n t) =
      (coefficient n:ℂ)*p^n/((n:ℂ)+2) := by
    have he : F n = fun t : ℝ => ((coefficient n:ℂ)*p^n)*(t:ℂ)^(n+1) := by
      funext t
      simp only [F, mul_pow, pow_succ]
      ring
    rw [he, intervalIntegral.integral_const_mul, integral_complex_monomial]
    push_cast
    ring
  have hi' := hi.mul_left (p^2)
  change HasSum (fun n => p^2*(∫ t : ℝ in (0)..1, F n t)) (weightedPrimitive p) at hi'
  convert hi' using 1
  funext n
  rw [hterm, pow_add]
  ring

end WP.Analysis.PainleveBorel
