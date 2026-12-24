import Papers.WP.Proof.Analysis.Painleve.CCH.NativeStableRootJet

/-! Real-tail boundedness and an actually integrable, arbitrarily small
L1 potential, derived from the original NativeSmall assumptions. -/
noncomputable section
namespace WP.Analysis.PainleveNativeStable
open WP.External.PainleveAnalytic PainleveNativeParameter PainleveBorel PainleveNativeAsymptotic
open MeasureTheory Set Filter
open scoped Topology

lemma sqrt_norm_le_real {t : ℝ} (ht : 1 ≤ t) : ‖Complex.sqrt (t : ℂ)‖ ≤ t := by
  have hs : ‖Complex.sqrt (t : ℂ)‖ ^ 2 = t := by
    rw [← norm_pow, principalSqrt_sq, Complex.norm_of_nonneg (by linarith)]
  nlinarith [norm_nonneg (Complex.sqrt (t : ℂ))]

lemma rootJet_real_bound (d : ℂ → ℂ) {C D t : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (ht : 1 ≤ t) (hd : ‖d (t : ℂ)‖ ≤ C / t ^ 2)
    (hd' : ‖deriv d (t : ℂ)‖ ≤ D / t ^ 2) :
    ‖rootJet d (t : ℂ) 0‖ ≤ C ∧ ‖rootJet d (t : ℂ) 1‖ ≤ C + D := by
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  have hs := sqrt_norm_le_real ht
  constructor
  · change ‖Complex.sqrt (t : ℂ) * d (t : ℂ)‖ ≤ C
    calc
      _ ≤ t * (C / t ^ 2) := by rw [norm_mul]; exact mul_le_mul hs hd (norm_nonneg _) ht0.le
      _ = C / t := by field_simp
      _ ≤ C := div_le_self hC ht
  · change ‖Complex.sqrt (t : ℂ) * (deriv d (t : ℂ) + d (t : ℂ) / (2 * (t : ℂ)))‖ ≤ C + D
    have hden : ‖(2 : ℂ) * (t : ℂ)‖ = 2 * t := by
      rw [norm_mul, Complex.norm_of_nonneg ht0.le]
      norm_num
    calc
      _ ≤ t * (‖deriv d (t : ℂ)‖ + ‖d (t : ℂ)‖ / (2 * t)) := by
        rw [norm_mul]
        exact mul_le_mul hs (by simpa only [norm_div, hden] using
          (norm_add_le (deriv d (t : ℂ)) (d (t : ℂ) / (2 * (t : ℂ))))) (norm_nonneg _) ht0.le
      _ ≤ t * (D / t ^ 2 + (C / t ^ 2) / (2 * t)) := by gcongr
      _ = D / t + C / (2 * t ^ 2) := by field_simp
      _ ≤ D + C := add_le_add (div_le_self hD ht)
        (div_le_self hC (by nlinarith))
      _ = _ := by ring

/-- Both square-root jet entries are genuinely bounded on a real tail. -/
theorem nativeDelta_rootJet_bounded (s : Side) (h : ℂ → ℂ) (hn : NativeSmall s h) :
    ∃ C R : ℝ, 0 < C ∧ 1 < R ∧ ∀ t : ℝ, R ≤ t → ∀ i : Fin 2,
      ‖rootJet (nativeDelta s h) (t : ℂ) i‖ ≤ C := by
  obtain ⟨C,R,hC,hR,hb⟩ := ConeDecay.real_tail (nativeDelta_derivative_flat s h hn 2 0)
  obtain ⟨D,S,hD,_hS,hd⟩ := ConeDecay.real_tail (nativeDelta_derivative_flat s h hn 1 1)
  refine ⟨C + D,max R S,by positivity,lt_max_of_lt_left hR,?_⟩
  intro t ht i
  have ht1 : 1 ≤ t := hR.le.trans ((le_max_left _ _).trans ht)
  have hh := rootJet_real_bound (nativeDelta s h) hC.le hD.le ht1
    (by simpa only [iteratedDeriv_zero] using hb t ((le_max_left _ _).trans ht))
    (by simpa only [iteratedDeriv_one] using hd t ((le_max_right _ _).trans ht))
  fin_cases i
  · exact hh.1.trans (by linarith)
  · exact hh.2

lemma ConeAnalytic.real_tail {f : ℂ → ℂ} (hf : ConeAnalytic f) :
    ∃ R : ℝ, 1 < R ∧ ∀ t : ℝ, R ≤ t → AnalyticAt ℂ f (t : ℂ) := by
  obtain ⟨R,_hR,ha⟩ := hf (1 / 2) (by norm_num) (by norm_num)
  refine ⟨max R 2,lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) (le_max_right _ _),?_⟩
  intro t ht
  have ht0 : 0 ≤ t := by have := (le_max_right R 2).trans ht; linarith
  exact ha (t : ℂ) (by simpa only [Complex.norm_of_nonneg ht0]
    using (le_max_left R 2).trans ht) (by
      simp only [Complex.norm_of_nonneg ht0, Complex.ofReal_re]; linarith)

lemma nativePotential_real_continuous (s : Side) (h : ℂ → ℂ) (hn : NativeSmall s h) :
    ∃ R : ℝ, 1 < R ∧ ContinuousOn (fun t : ℝ => nativePotential s h (t : ℂ)) (Ici R) := by
  obtain ⟨R,hR,ha⟩ := ConeAnalytic.real_tail (nativeSmall_cone_analytic s h hn)
  obtain ⟨S,_hS,hg⟩ := ConeAnalytic.real_tail (nativeSmall_cone_analytic s (actualNativeSolution s)
    (actualNativeSolution_nativeSmall s))
  refine ⟨max R S,lt_max_of_lt_left hR,?_⟩
  intro t ht
  have ht0 : (t : ℂ) ≠ 0 := by
    apply Complex.ofReal_ne_zero.mpr
    linarith [hR.trans_le ((le_max_left _ _).trans ht)]
  have hv : AnalyticAt ℂ (nativePotential s h) (t : ℂ) := by
    exact (((ha t ((le_max_left _ _).trans ht)).add
      (hg t ((le_max_right _ _).trans ht))).div_const (c := 2)).sub
      (analyticAt_const.div (analyticAt_const.mul (analyticAt_id.pow 2))
        (mul_ne_zero (by norm_num) (pow_ne_zero _ ht0)))
  exact (hv.differentiableAt.hasDerivAt.comp_ofReal.continuousAt).continuousWithinAt

lemma nativePotential_real_bound (s : Side) (h : ℂ → ℂ) (hn : NativeSmall s h) :
    ∃ K R : ℝ, 0 < K ∧ 1 < R ∧ ∀ t : ℝ, R ≤ t →
      ‖nativePotential s h (t : ℂ)‖ ≤ K / t ^ 2 := by
  obtain ⟨C,R,hC,hR,hb⟩ := ConeDecay.real_tail ((nativeSmall_cone_decay s h hn).weaken
    (by norm_num : 2 ≤ 4))
  obtain ⟨D,S,hD,_hS,hd⟩ := ConeDecay.real_tail ((nativeSmall_cone_decay s (actualNativeSolution s)
    (actualNativeSolution_nativeSmall s)).weaken (by norm_num : 2 ≤ 4))
  refine ⟨C + D + 1,max R S,by positivity,lt_max_of_lt_left hR,?_⟩
  intro t ht
  have ht0 : 0 < t := (zero_lt_one.trans hR).trans_le ((le_max_left _ _).trans ht)
  have hh := hb t ((le_max_left _ _).trans ht)
  have hg := hd t ((le_max_right _ _).trans ht)
  calc
    _ ≤ (‖h (t : ℂ)‖ + ‖actualNativeSolution s (t : ℂ)‖) / 2 + 1 / (4 * t ^ 2) := by
      unfold nativePotential
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_div]
        norm_num only [Complex.norm_ofNat]
        exact div_le_div_of_nonneg_right (norm_add_le _ _) (by norm_num)
      · simp only [norm_div, norm_one, norm_mul, norm_pow,
          Complex.norm_ofNat, Complex.norm_of_nonneg ht0.le]
        rfl
    _ ≤ (C / t ^ 2 + D / t ^ 2) / 2 + 1 / (4 * t ^ 2) := by gcongr
    _ ≤ (C + D + 1) / t ^ 2 := by
      apply (le_div_iff₀ (pow_pos ht0 2)).mpr
      field_simp
      nlinarith

lemma integrable_inverse_square {T : ℝ} (hT : 0 < T) :
    IntegrableOn (fun t : ℝ => 1 / t ^ 2) (Ici T) := by
  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  convert integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hT using 1
  funext t
  simp

lemma integral_inverse_square {T : ℝ} (hT : 0 < T) :
    (∫ t : ℝ in Ici T, 1 / t ^ 2) = 1 / T := by
  rw [integral_Ici_eq_integral_Ioi]
  have he : (fun t : ℝ => 1 / t ^ 2) = (fun t => t ^ (-2 : ℝ)) := by
    funext t
    simp
  rw [he, integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hT]
  norm_num [Real.rpow_neg_one]

/-- The actual perturbation is integrable with arbitrarily small tail L1 norm. -/
theorem nativePotential_small_integrable_tail (s : Side) (h : ℂ → ℂ)
    (hn : NativeSmall s h) (η : ℝ) (hη : 0 < η) :
    ∃ T : ℝ, 1 < T ∧
      ContinuousOn (fun t : ℝ => nativePotential s h (t : ℂ)) (Ici T) ∧
      IntegrableOn (fun t : ℝ => nativePotential s h (t : ℂ)) (Ici T) ∧
      (∫ t : ℝ in Ici T, ‖nativePotential s h (t : ℂ)‖) < η := by
  obtain ⟨K,R,hK,hR,hb⟩ := nativePotential_real_bound s h hn
  obtain ⟨S,_hS,hc⟩ := nativePotential_real_continuous s h hn
  let T := max (max R S) (K / η + 1)
  have hTR : R ≤ T := (le_max_left _ _).trans (le_max_left _ _)
  have hTS : S ≤ T := (le_max_right _ _).trans (le_max_left _ _)
  have hT : 1 < T := hR.trans_le hTR
  have hc' := hc.mono (Ici_subset_Ici.mpr hTS)
  have hbound : ∀ t ∈ Ici T, ‖nativePotential s h (t : ℂ)‖ ≤ K * (1 / t ^ 2) := by
    intro t ht
    simpa only [mul_one_div] using hb t (hTR.trans ht)
  have hi := (integrable_inverse_square (zero_lt_one.trans hT)).const_mul K
  have hv : IntegrableOn (fun t : ℝ => nativePotential s h (t : ℂ)) (Ici T) := by
    apply hi.mono' (hc'.aestronglyMeasurable measurableSet_Ici)
    exact (ae_restrict_iff' measurableSet_Ici).mpr (ae_of_all _ hbound)
  refine ⟨T,hT,hc',hv,?_⟩
  calc
    _ ≤ ∫ t : ℝ in Ici T, K * (1 / t ^ 2) := integral_mono_ae hv.norm hi
      ((ae_restrict_iff' measurableSet_Ici).mpr (ae_of_all _ hbound))
    _ = K / T := by rw [integral_const_mul, integral_inverse_square
      (zero_lt_one.trans hT), mul_one_div]
    _ < η := by
      apply (div_lt_iff₀ (zero_lt_one.trans hT)).mpr
      have hh : K / η < T := lt_of_lt_of_le (by linarith) (le_max_right _ _)
      have := (div_lt_iff₀ hη).mp hh
      linarith

end WP.Analysis.PainleveNativeStable
