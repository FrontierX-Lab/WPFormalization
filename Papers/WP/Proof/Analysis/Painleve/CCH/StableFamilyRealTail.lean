import Papers.WP.Proof.Analysis.Painleve.CCH.NativeRealTailComparison
import Papers.WP.Proof.Analysis.Painleve.CCH.StableNativeBridgeIdentity

/-! Actual inverse-square scalar jets and identification of the constructed
family with every NativeSmall function on a positive real tail. -/
noncomputable section
namespace WP.Analysis.PainleveCCHActual
open Set Filter MeasureTheory Complex
open WP.External.PainleveAnalytic
open WP.Analysis.PainleveBorel WP.Analysis.PainleveNativeParameter
open WP.Analysis.PainleveSectorStable
open WP.Analysis.PainleveNativeStable WP.Analysis.PainleveNativeAsymptotic
open scoped Topology BoundedContinuousFunction

lemma nativeSmall_real_inverse_square (s : Side) (h : ℂ → ℂ) (hn : NativeSmall s h) :
    ∃ C R : ℝ, 0 < C ∧ 1 < R ∧ ∀ t : ℝ, R ≤ t →
      ‖h (t : ℂ)‖ ≤ C / t ^ 2 ∧ ‖deriv h (t : ℂ)‖ ≤ C / t ^ 2 := by
  obtain ⟨C, R, hC, hR, hb⟩ := ConeDecay.real_tail
    ((nativeSmall_cone_decay s h hn).weaken (by norm_num : 2 ≤ 4))
  obtain ⟨D, S, hD, _, hd⟩ := ConeDecay.real_tail
    ((ConeDecay.iteratedDeriv (nativeSmall_cone_analytic s h hn)
      (nativeSmall_cone_decay s h hn) 1).weaken
      (by norm_num : 2 ≤ 4 + 1))
  refine ⟨C + D, max R S, by positivity, lt_max_of_lt_left hR, ?_⟩
  intro t ht
  constructor
  · exact (hb t ((le_max_left _ _).trans ht)).trans
      (div_le_div_of_nonneg_right (by linarith) (sq_nonneg t))
  · simpa only [iteratedDeriv_one] using
      (hd t ((le_max_right _ _).trans ht)).trans
        (div_le_div_of_nonneg_right (by linarith) (sq_nonneg t))

lemma realAmplitude_inverse_square (d : ℝ → ℂ) (L : ℂ)
    (hlim : Tendsto (fun t : ℝ => sqrt (t : ℂ) * exp (t : ℂ) * d t) atTop (𝓝 L)) :
    ∃ C R : ℝ, 0 < C ∧ 1 < R ∧ ∀ t : ℝ, R ≤ t → ‖d t‖ ≤ C / t ^ 2 := by
  have hb := hlim.norm.eventually_lt_const (show ‖L‖ < ‖L‖ + 1 by linarith)
  obtain ⟨R, hbound⟩ := eventually_atTop.mp hb
  refine ⟨2 * (‖L‖ + 1), max R 2, by positivity, lt_max_of_lt_right (by norm_num), ?_⟩
  intro t ht
  have ht1 : 1 ≤ t := (show (1 : ℝ) ≤ 2 by norm_num).trans ((le_max_right _ _).trans ht)
  have ht0 : 0 < t := zero_lt_one.trans_le ht1
  have hsq : ‖sqrt (t : ℂ)‖ ^ 2 = t := by
    rw [← norm_pow, principalSqrt_sq, Complex.norm_of_nonneg ht0.le]
  have hs : 1 ≤ ‖sqrt (t : ℂ)‖ := by nlinarith [norm_nonneg (sqrt (t : ℂ))]
  have hb₁ := (hbound t ((le_max_left _ _).trans ht)).le
  rw [norm_mul, norm_mul, exp_real_norm] at hb₁
  have he : Real.exp t * ‖d t‖ ≤ ‖L‖ + 1 := by
    have hm := mul_le_mul_of_nonneg_right hs (Real.exp_pos t).le
    have hn := mul_le_mul_of_nonneg_right hm (norm_nonneg (d t))
    nlinarith
  have hpow : t ^ 2 / 2 ≤ Real.exp t := by
    simpa only [Nat.factorial_two, Nat.cast_ofNat] using Real.pow_div_factorial_le_exp t ht0.le 2
  calc
    ‖d t‖ ≤ (‖L‖ + 1) / Real.exp t := (le_div_iff₀ (Real.exp_pos t)).mpr (by nlinarith)
    _ ≤ (‖L‖ + 1) / (t ^ 2 / 2) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hpow
    _ = _ := by ring

lemma stableFamily_real_inverse_square {s : Side} {R D : ℝ}
    (hR : 0 < R) (hD : 0 ≤ D)
    (hh : AnalyticOnNhd ℂ (actualNativeSolution s) (stableWedge s R))
    (hp : ∀ z : WedgePoint s R, ‖stableLinearPotential s z‖ ≤ D / ‖(z : ℂ)‖ ^ 2)
    (C : ℂ) (A : StableSpace s R)
    (ha : AnalyticOnNhd ℂ (stableExtend A) (stableInterior s R))
    (hfix : ∀ z, A z = C + ∫ t : ℝ in Ioi 0, stableKernel A z t) :
    ∃ K T : ℝ, 0 < K ∧ 1 < T ∧ ∀ t : ℝ, T ≤ t →
      ‖stableNativeCandidate A (t : ℂ)‖ ≤ K / t ^ 2 ∧
      ‖deriv (stableNativeCandidate A) (t : ℂ)‖ ≤ K / t ^ 2 := by
  obtain ⟨K₀, T₀, hK₀, hT₀, hb₀⟩ := nativeSmall_real_inverse_square s
    (actualNativeSolution s) (actualNativeSolution_nativeSmall s)
  obtain ⟨K₁, T₁, hK₁, _, hb₁⟩ := realAmplitude_inverse_square _ C
    (stableNativeCandidate_positiveReal_difference_limit hR hD hh hp C A hfix)
  obtain ⟨K₂, T₂, hK₂, _, hb₂⟩ := realAmplitude_inverse_square _ (-C)
    (stableNativeCandidate_positiveReal_derivative_difference_limit hR hD hh hp C A ha hfix)
  refine ⟨K₀ + K₁ + K₂, max (max T₀ T₁) T₂, by positivity,
    hT₀.trans_le ((le_max_left _ _).trans (le_max_left _ _)), ?_⟩
  intro t ht
  have ht₀ := (le_max_left T₀ T₁).trans ((le_max_left _ _).trans ht)
  have ht₁ := (le_max_right T₀ T₁).trans ((le_max_left _ _).trans ht)
  have ht₂ := (le_max_right (max T₀ T₁) T₂).trans ht
  have hb := hb₀ t ht₀
  constructor
  · calc
      _ = ‖actualNativeSolution s (t : ℂ) +
          (stableNativeCandidate A (t : ℂ) - actualNativeSolution s (t : ℂ))‖ := by
        congr 1
        ring
      _ ≤ ‖actualNativeSolution s (t : ℂ)‖ +
          ‖stableNativeCandidate A (t : ℂ) - actualNativeSolution s (t : ℂ)‖ := norm_add_le _ _
      _ ≤ K₀ / t ^ 2 + K₁ / t ^ 2 := add_le_add hb.1 (hb₁ t ht₁)
      _ ≤ _ := by
        rw [← add_div]
        exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg t)
  · calc
      _ = ‖deriv (actualNativeSolution s) (t : ℂ) +
          (deriv (stableNativeCandidate A) (t : ℂ) -
            deriv (actualNativeSolution s) (t : ℂ))‖ := by
        congr 1
        ring
      _ ≤ ‖deriv (actualNativeSolution s) (t : ℂ)‖ +
          ‖deriv (stableNativeCandidate A) (t : ℂ) -
            deriv (actualNativeSolution s) (t : ℂ)‖ := norm_add_le _ _
      _ ≤ K₀ / t ^ 2 + K₂ / t ^ 2 := add_le_add hb.2 (hb₂ t ht₂)
      _ ≤ _ := by
        rw [← add_div]
        exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg t)

lemma stableFamily_real_tail_equal (s : Side) (h : ℂ → ℂ) (hn : NativeSmall s h)
    {R D : ℝ} (hR : 0 < R) (hD : 0 ≤ D)
    (hh : AnalyticOnNhd ℂ (actualNativeSolution s) (stableWedge s R))
    (hp : ∀ z : WedgePoint s R, ‖stableLinearPotential s z‖ ≤ D / ‖(z : ℂ)‖ ^ 2)
    (A : StableSpace s R)
    (ha : AnalyticOnNhd ℂ (stableExtend A) (stableInterior s R))
    (hfix : ∀ z, A z = actualRealStableParameter s h +
      ∫ t : ℝ in Ioi 0, stableKernel A z t) :
    ∃ K : ℝ, 0 < K ∧ ∀ t : ℝ, K ≤ t →
      h (t : ℂ) = stableNativeCandidate A (t : ℂ) := by
  obtain ⟨Ch, Rh, hCh, hRh, hbh⟩ := nativeSmall_real_inverse_square s h hn
  obtain ⟨Cg, Rg, hCg, _, hbg⟩ :=
    stableFamily_real_inverse_square hR hD hh hp (actualRealStableParameter s h) A ha hfix
  obtain ⟨Ra, _, hdata⟩ := nativeSmall_cone_data s h hn (1 / 2) (by norm_num) (by norm_num)
  let T := max (max (max Rh Rg) Ra) (R + 2)
  have htRh : Rh ≤ T := (le_max_left Rh Rg).trans
    ((le_max_left (max Rh Rg) Ra).trans (le_max_left _ _))
  have htRg : Rg ≤ T := (le_max_right Rh Rg).trans
    ((le_max_left (max Rh Rg) Ra).trans (le_max_left _ _))
  have htRa : Ra ≤ T := (le_max_right (max Rh Rg) Ra).trans (le_max_left _ _)
  have htR : R < T := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hT : 1 < T := hRh.trans_le htRh
  have hpair (t : ℝ) (ht : T ≤ t) :
      (AnalyticAt ℂ h (t : ℂ) ∧
        deriv (deriv h) (t : ℂ) + deriv h (t : ℂ) / (t : ℂ) - h (t : ℂ) -
          (h (t : ℂ)) ^ 2 / 2 - (392 / 625 : ℂ) / (t : ℂ) ^ 4 = 0) ∧
      AnalyticAt ℂ (stableNativeCandidate A) (t : ℂ) := by
    have ht0 : 0 < t := zero_lt_one.trans (hT.trans_le ht)
    have hd := hdata (t : ℂ)
      (by simpa only [Complex.norm_of_nonneg ht0.le] using htRa.trans ht)
      (by simp only [Complex.norm_of_nonneg ht0.le, Complex.ofReal_re]; linarith)
    exact ⟨hd, stableNativeCandidate_analytic hR hh A ha _
      (positiveReal_mem_stableInterior hR (htR.trans_le ht))⟩
  apply native_real_tail_equal_of_actual_parameter s h (stableNativeCandidate A) hn T hT
    (fun t ht => ⟨(hpair t ht).1.1, (hpair t ht).2⟩)
    (fun t ht => ⟨(hpair t ht).1.2,
      stableNativeCandidate_ode hR hD hh hp (actualRealStableParameter s h) A ha hfix
        (positiveReal_mem_stableInterior hR (htR.trans_le ht))⟩)
  · refine ⟨Ch + Cg, by positivity, ?_⟩
    intro t ht
    have hb := hbh t (htRh.trans ht)
    have gb := hbg t (htRg.trans ht)
    have hc₁ : Ch / t ^ 2 ≤ (Ch + Cg) / t ^ 2 :=
      div_le_div_of_nonneg_right (by linarith) (sq_nonneg t)
    have hc₂ : Cg / t ^ 2 ≤ (Ch + Cg) / t ^ 2 :=
      div_le_div_of_nonneg_right (by linarith) (sq_nonneg t)
    exact ⟨hb.1.trans hc₁, gb.1.trans hc₂, hb.2.trans hc₁, gb.2.trans hc₂⟩
  · exact stableNativeCandidate_positiveReal_difference_limit hR hD hh hp
      (actualRealStableParameter s h) A hfix

/-- The family matching the actual parameter is constructed, and its real-tail
identification is proved from the generic scalar ODE uniqueness theorem. -/
theorem exists_real_matched_stableFamily (s : Side) (h : ℂ → ℂ) (hn : NativeSmall s h) :
    ∃ R : ℝ, ∃ hR : 0 < R, ∃ A : StableSpace s R,
      AnalyticOnNhd ℂ (stableNativeCandidate A) (stableInterior s R) ∧
      ContinuousOn (stableNativeCandidate A) (stableWedge s R) ∧
      (∃ K : ℝ, 0 < K ∧ ∀ t : ℝ, K ≤ t → h (t : ℂ) = stableNativeCandidate A (t : ℂ)) ∧
      Tendsto (fun t : ↥(Ici R) =>
        sqrt (selectedWedgePoint s hR t : ℂ) * exp (selectedWedgePoint s hR t : ℂ) *
          stableNativeCandidate A (selectedWedgePoint s hR t))
        (comap (fun t : ↥(Ici R) => (t : ℝ)) atTop) (𝓝 (actualRealStableParameter s h)) := by
  obtain ⟨R, D, hR, hD, hh, hp, _, A, _, hfix, ha⟩ :=
    exists_actual_analytic_stableAmplitude s (actualRealStableParameter s h)
  exact ⟨R, hR, A, stableNativeCandidate_analytic hR hh A ha,
    stableNativeCandidate_continuousOn hR hh A,
    stableFamily_real_tail_equal s h hn hR hD hh hp A ha hfix,
    stableNativeCandidate_selected_limit hR hD hh hp (actualRealStableParameter s h) A hfix⟩

end WP.Analysis.PainleveCCHActual
