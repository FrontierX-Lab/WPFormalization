import Papers.WP.Proof.Probability.StrongWienerHolder

/-! A continuous Gaussian increment process with variance bounded by a
constant times distance to the power p is Hölder for every exponent below
p/2 on the original time interval. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Filter ProbabilityTheory Set
open scoped NNReal ENNReal
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.LimitComparison

private theorem gaussian_even_moment (v : ℝ≥0) (n : ℕ) :
    ∫⁻ x : ℝ, ENNReal.ofReal |x| ^ (2 * n : ℕ) ∂gaussianReal 0 v =
      (Nat.doubleFactorial (2 * n - 1) : ℝ≥0∞) * (v : ℝ≥0∞) ^ n := by
  simp_rw [← fun x : ℝ => ENNReal.ofReal_pow (n := 2 * n) (abs_nonneg x)]
  rw [← ofReal_integral_eq_lintegral_ofReal]
  · simp_rw [pow_two_mul_abs]
    rw [← centralMoment_of_integral_id_eq_zero _ (by simp), ← NNReal.sq_sqrt v,
      centralMoment_fun_two_mul_gaussianReal]
    rw [ENNReal.ofReal_mul (pow_nonneg (NNReal.coe_nonneg _) _),
      ENNReal.ofReal_pow (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_natCast, pow_mul, ← ENNReal.coe_pow, NNReal.sq_sqrt, mul_comm]
  · simp_rw [← Real.norm_eq_abs]
    exact (IsGaussian.memLp_id _ _ (ENNReal.natCast_ne_top (2 * n))).integrable_norm_pow'
  · exact ae_of_all _ fun _ => by positivity

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : ℝ≥0 → Ω → ℝ} {K p : ℝ≥0}

omit [IsProbabilityMeasure μ] in
private theorem gaussian_kolmogorov (hm : ∀ s, Measurable (F s))
    (hvar : ∀ s t, ∃ v : ℝ≥0, HasLaw (fun ω => F s ω - F t ω) (gaussianReal 0 v) μ ∧
      (v : ℝ≥0∞) ≤ K * edist s t ^ (p : ℝ)) (hp : 0 < p) {n : ℕ} (hn : 0 < n) :
    IsAEKolmogorovProcess F μ ((2 * n : ℕ) : ℝ) ((p : ℝ) * n)
      ((Nat.doubleFactorial (2 * n - 1) : ℝ≥0) * K ^ n) := by
  apply IsKolmogorovProcess.IsAEKolmogorovProcess
  refine ⟨fun s t => ?_, fun s t => ?_, by positivity, by positivity⟩
  · rw [← BorelSpace.measurable_eq]
    exact (hm s).prodMk (hm t)
  · obtain ⟨v, hv, hb⟩ := hvar s t
    rw [ENNReal.rpow_mul, ENNReal.rpow_natCast]
    simp only [ENNReal.rpow_natCast]
    have h := hv.lintegral_comp
      (f := fun x : ℝ => ENNReal.ofReal |x| ^ (2 * n : ℕ)) (by fun_prop)
    rw [gaussian_even_moment] at h
    simp only [edist_dist, Real.dist_eq]
    apply h.trans_le
    apply le_trans (mul_le_mul_right (pow_le_pow_left' hb n) _)
    rw [mul_pow, ← mul_assoc]
    simp only [edist_dist, ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.coe_natCast]
    exact le_rfl

theorem ae_holder_gaussian (hm : ∀ s, Measurable (F s))
    (hc : ∀ ω, Continuous fun s => F s ω)
    (hvar : ∀ s t, ∃ v : ℝ≥0, HasLaw (fun ω => F s ω - F t ω) (gaussianReal 0 v) μ ∧
      (v : ℝ≥0∞) ≤ K * edist s t ^ (p : ℝ))
    {β : ℝ≥0} (hb : 0 < β) (hp : 2 * β < p) :
    ∀ᵐ ω ∂μ, ∃ C : ℝ≥0, HolderOnWith C β (fun s => F s ω) (Icc 0 1) := by
  have he : 0 < (p : ℝ) - 2 * β := sub_pos.mpr (by exact_mod_cast hp)
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / ((p : ℝ) - 2 * β))
  have hn' : 0 < n := by exact_mod_cast (show (0 : ℝ) < n from (by positivity : 0 < 1 /
    ((p : ℝ) - 2 * β)).trans hn)
  have hgap := (div_lt_iff₀ he).mp hn
  have hβ : 0 < (β : ℝ) := by exact_mod_cast hb
  have hβ' : (β : ℝ) < ((p : ℝ) * n - 1) / ((2 * n : ℕ) : ℝ) := by
    rw [lt_div_iff₀ (by positivity)]
    push_cast
    linarith only [hgap]
  have hpn : (1 : ℝ) < (p : ℝ) * n := by
    linarith only [hgap, mul_pos hβ (show (0 : ℝ) < n by positivity)]
  let cover := isCoverWithBoundedCoveringNumber_Ico_nnreal
  let U : Set ℝ≥0 := Ico 0 ((1 : ℕ) + 1)
  have hu : IsOpen U := cover.isOpen 1
  obtain ⟨Y, _, hMod, hHolder⟩ := exists_modification_holder_aux (cover.hasBoundedCoveringNumber 1)
    hu (gaussian_kolmogorov hm hvar (lt_trans (by positivity) hp) hn')
    (cover.c_ne_top 1) zero_lt_one hpn hb hβ'
  have hSame : ∀ᵐ ω ∂μ, ∀ t ∈ U, edist (Y t ω) (F t ω) = 0 := by
    apply indistinguishable_of_edist_modification_on hu
    · exact Eventually.of_forall fun ω => (hHolder ω).choose_spec.continuousOn hb
    · exact Eventually.of_forall fun ω => (hc ω).continuousOn
    · intro t ht
      filter_upwards [hMod t ht] with ω hω
      rw [hω, edist_self]
  filter_upwards [hSame] with ω hω
  obtain ⟨C, hC⟩ := hHolder ω
  refine ⟨C, (hC.congr_edist ?_).mono (show Icc 0 1 ⊆ U from ?_)⟩
  · intro s t hs ht
    rw [edist_eq_zero.mp (hω s hs), edist_eq_zero.mp (hω t ht)]
  · intro t ht
    exact ⟨ht.1, ht.2.trans_lt (by norm_num)⟩

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.LimitComparison
