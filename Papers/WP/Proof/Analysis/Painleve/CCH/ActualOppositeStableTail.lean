import Papers.WP.Proof.Analysis.Painleve.CCH.ActualOrderedRealAmplitude

/-! A lower-wedge stable family with the actual ordered multiplier is
identified with the actual upper function using ordinary real-tail data.
The upper function is never asserted to satisfy NativeSmall.lower. -/
noncomputable section
namespace WP.Analysis.PainleveActualTwoSector
open Set Filter Complex
open WP.External.PainleveAnalytic
open PainleveBorel PainleveOrderedJumpActual PainleveCCHActual PainleveNativeStable
open PainleveSectorStable PainleveNativeAsymptotic
open scoped Topology BoundedContinuousFunction

lemma actual_opposite_stable_real_tail {R D : ℝ}
    (hR : 0 < R) (hD : 0 ≤ D)
    (hh : AnalyticOnNhd ℂ (actualNativeSolution .lower) (stableWedge .lower R))
    (hp : ∀ z : WedgePoint .lower R, ‖stableLinearPotential .lower z‖ ≤ D / ‖(z : ℂ)‖ ^ 2)
    (A : StableSpace .lower R)
    (ha : AnalyticOnNhd ℂ (stableExtend A) (stableInterior .lower R))
    (hfix : ∀ z, A z = nativeStokesMultiplier + ∫ t : ℝ in Ioi 0, stableKernel A z t) :
    ∃ K : ℝ, 0 < K ∧ ∀ t : ℝ, K ≤ t →
      actualNativeSolution .upper (t : ℂ) = stableNativeCandidate A (t : ℂ) := by
  obtain ⟨Ch, Rh, hCh, hRh, hbh⟩ := nativeSmall_real_inverse_square .upper
    (actualNativeSolution .upper) (actualNativeSolution_nativeSmall .upper)
  obtain ⟨Cg, Rg, hCg, _, hbg⟩ :=
    stableFamily_real_inverse_square hR hD hh hp nativeStokesMultiplier A ha hfix
  obtain ⟨Ra, _, hdata⟩ := nativeSmall_cone_data .upper (actualNativeSolution .upper)
    (actualNativeSolution_nativeSmall .upper) (1 / 2) (by norm_num) (by norm_num)
  let T := max (max (max Rh Rg) Ra) (R + 2)
  have htRh : Rh ≤ T := (le_max_left Rh Rg).trans
    ((le_max_left (max Rh Rg) Ra).trans (le_max_left _ _))
  have htRg : Rg ≤ T := (le_max_right Rh Rg).trans
    ((le_max_left (max Rh Rg) Ra).trans (le_max_left _ _))
  have htRa : Ra ≤ T := (le_max_right (max Rh Rg) Ra).trans (le_max_left _ _)
  have htR : R < T := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hT : 1 < T := hRh.trans_le htRh
  have hpair (t : ℝ) (ht : T ≤ t) :
      (AnalyticAt ℂ (actualNativeSolution .upper) (t : ℂ) ∧
        deriv (deriv (actualNativeSolution .upper)) (t : ℂ) +
          deriv (actualNativeSolution .upper) (t : ℂ) / (t : ℂ) -
          actualNativeSolution .upper (t : ℂ) -
          (actualNativeSolution .upper (t : ℂ)) ^ 2 / 2 -
          (392 / 625 : ℂ) / (t : ℂ) ^ 4 = 0) ∧
      AnalyticAt ℂ (stableNativeCandidate A) (t : ℂ) := by
    have ht0 : 0 < t := zero_lt_one.trans (hT.trans_le ht)
    have hd := hdata (t : ℂ)
      (by simpa only [Complex.norm_of_nonneg ht0.le] using htRa.trans ht)
      (by simp only [Complex.norm_of_nonneg ht0.le, Complex.ofReal_re]; linarith)
    exact ⟨hd, stableNativeCandidate_analytic hR hh A ha _
      (positiveReal_mem_stableInterior hR (htR.trans_le ht))⟩
  apply native_real_tail_equal_of_same_amplitude (actualNativeSolution .upper)
    (stableNativeCandidate A) (actualNativeSolution .lower) nativeStokesMultiplier T hT
    (fun t ht => ⟨(hpair t ht).1.1, (hpair t ht).2⟩)
    (fun t ht => ⟨(hpair t ht).1.2,
      stableNativeCandidate_ode hR hD hh hp nativeStokesMultiplier A ha hfix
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
  · exact actual_upper_lower_real_amplitude
  · exact stableNativeCandidate_positiveReal_difference_limit hR hD hh hp
      nativeStokesMultiplier A hfix

/-- The actual opposite family is constructed; the only amplitude is the
already proved ordered expression, not an input matching condition. -/
theorem exists_actual_opposite_stableFamily :
    ∃ R : ℝ, ∃ hR : 0 < R, ∃ A : StableSpace .lower R,
      AnalyticOnNhd ℂ (stableNativeCandidate A) (stableInterior .lower R) ∧
      ContinuousOn (stableNativeCandidate A) (stableWedge .lower R) ∧
      (∃ K : ℝ, 0 < K ∧ ∀ t : ℝ, K ≤ t →
        actualNativeSolution .upper (t : ℂ) = stableNativeCandidate A (t : ℂ)) ∧
      Tendsto (fun t : ↥(Ici R) =>
        sqrt (selectedWedgePoint .lower hR t : ℂ) *
          exp (selectedWedgePoint .lower hR t : ℂ) *
          stableNativeCandidate A (selectedWedgePoint .lower hR t))
        (comap (fun t : ↥(Ici R) => (t : ℝ)) atTop) (𝓝 nativeStokesMultiplier) := by
  obtain ⟨R, D, hR, hD, hh, hp, _, A, _, hfix, ha⟩ :=
    exists_actual_analytic_stableAmplitude .lower nativeStokesMultiplier
  exact ⟨R, hR, A, stableNativeCandidate_analytic hR hh A ha,
    stableNativeCandidate_continuousOn hR hh A,
    actual_opposite_stable_real_tail hR hD hh hp A ha hfix,
    stableNativeCandidate_selected_limit hR hD hh hp nativeStokesMultiplier A hfix⟩

end WP.Analysis.PainleveActualTwoSector
