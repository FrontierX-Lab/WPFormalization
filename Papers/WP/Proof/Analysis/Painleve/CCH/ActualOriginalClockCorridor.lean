import Papers.WP.Proof.Analysis.Painleve.CCH.ActualCompactClockCorridor

/-! Actual original-family clock coefficients enter every fixed middle corridor. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace WP.Analysis.PainleveClockDomain
open Complex Set Filter Metric MeasureTheory
open PainleveGlobalSlowFlow PainleveGlobalPeriods PainleveGlobalUnivalence
open PainleveUnboundedSchwarz PainleveSchwarzMiddle PainleveOriginalSchwarz PainleveCardano
open PainleveNote9FullDomain PainleveNativeElliptic PainleveOriginalBulkQ
open PainleveBulkSchwarzPhase PainleveBulkAdiabatic PainleveFiniteBulk PainleveCompactReturn
open PainleveNearZeroReturn PainlevePositivePrefix PainlevePositiveSuffix PainleveCriticalSegment
open PainleveInitialMatching PainleveEntranceSequence PainleveEntranceEnergy PainleveLogEntrance
open PainleveNativeEnergy PainleveNativeActual PainleveOriginalContour
open scoped _root_.Topology

def originalFrequencyScale (x b : ℂ) : ℂ :=
  actualBulkFrequency b * (‖x‖ : ℂ) / (2 * (Real.pi : ℂ))

def firstReturnClock (x : ℕ → ℂ) (p : ℕ → Fin 3 → PrefixSpace)
    (c : ℕ → PrefixSpace) (q : ℕ → Fin 3 → PrefixSpace) (n : ℕ) (t : ℝ) : ℂ :=
  globalOriginalSchwarz (upperEnergy (firstReturnPoint x p c q n)) +
    originalFrequencyScale (x n) (firstReturnPoint x p c q n) * (t : ℂ)

lemma matched_original_scaled_position {w x : ℕ → ℂ} {N₀ : ℕ}
    (hm : HasOriginalMatchingData w x N₀)
    (p : ℕ → Fin 3 → PrefixSpace) (c : ℕ → PrefixSpace) (q : ℕ → Fin 3 → PrefixSpace)
    (hcy : ∀ᶠ n in atTop,
      IsActualSevenPieceCycle (x n) (upperEnergy (x n)) (p n) (c n) (q n)) :
    Tendsto (fun n => x n / (windowScale n : ℂ)) atTop (𝓝 (-I)) := by
  have hflux := actual_seven_cycle_leading_flux hm p c q hcy
  have hX := (matched_first_return_scaled_limits hm p c q hcy hflux).1
  have hR := matched_first_return_relative hm p c q hcy
  have hh := hX.div hR (by norm_num : (1 : ℂ) ≠ 0)
  have he : ∀ᶠ n in atTop,
      (firstReturnPoint x p c q n / (windowScale n : ℂ)) /
        (firstReturnPoint x p c q n / x n) = x n / (windowScale n : ℂ) := by
    filter_upwards [hR.eventually_ne (by norm_num : (1 : ℂ) ≠ 0),
      windowScale_tendsto.eventually_gt_atTop 0] with n hn hr
    have hF := (div_ne_zero_iff.mp hn).1
    have hx := (div_ne_zero_iff.mp hn).2
    have hρ : (windowScale n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    field_simp [hF, hx, hρ]
  simpa only [div_one] using hh.congr' he

lemma matched_original_inverse_direction {w x : ℕ → ℂ} {N₀ : ℕ}
    (hm : HasOriginalMatchingData w x N₀)
    (p : ℕ → Fin 3 → PrefixSpace) (c : ℕ → PrefixSpace) (q : ℕ → Fin 3 → PrefixSpace)
    (hcy : ∀ᶠ n in atTop,
      IsActualSevenPieceCycle (x n) (upperEnergy (x n)) (p n) (c n) (q n)) :
    Tendsto (fun n => (‖x n‖ : ℂ) / x n) atTop (𝓝 I) := by
  have hX := matched_original_scaled_position hm p c q hcy
  have hN := Complex.continuous_ofReal.continuousAt.tendsto.comp hX.norm
  have hh := hN.div hX (by norm_num : (-I : ℂ) ≠ 0)
  have he : ∀ᶠ n in atTop,
      (‖x n / (windowScale n : ℂ)‖ : ℂ) / (x n / (windowScale n : ℂ)) =
        (‖x n‖ : ℂ) / x n := by
    filter_upwards [hm.2.2.2.2.2.1.eventually_gt_atTop 0,
      windowScale_tendsto.eventually_gt_atTop 0] with n hx hr
    have hxn := norm_pos_iff.mp hx
    have hρ : (windowScale n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    rw [norm_div, norm_real, Real.norm_eq_abs, abs_of_pos hr]
    push_cast
    field_simp [hxn, hρ]
  convert hh.congr' he using 1
  norm_num

theorem frequency_scale_of_Q_ratio {x b : ℕ → ℂ}
    (hQ : Tendsto (fun n => actualQ (b n) / x n) atTop (𝓝 (-24 / 5 : ℂ)))
    (hDir : Tendsto (fun n => (‖x n‖ : ℂ) / x n) atTop (𝓝 I)) :
    Tendsto (fun n => originalFrequencyScale (x n) (b n)) atTop (𝓝 1) := by
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hh := (((tendsto_const_nhds (x := 48 * (Real.pi : ℂ) * I)).div
    ((tendsto_const_nhds (x := (5 : ℂ))).mul hQ) (by norm_num)).mul hDir).div_const
      (2 * (Real.pi : ℂ))
  have he : ∀ᶠ n in atTop,
      (48 * (Real.pi : ℂ) * I / (5 * (actualQ (b n) / x n)) *
        ((‖x n‖ : ℂ) / x n)) / (2 * (Real.pi : ℂ)) =
          originalFrequencyScale (x n) (b n) := by
    filter_upwards [hQ.eventually_ne (by norm_num : (-24 / 5 : ℂ) ≠ 0)] with n hn
    have hq := (div_ne_zero_iff.mp hn).1
    have hx := (div_ne_zero_iff.mp hn).2
    dsimp [originalFrequencyScale, actualBulkFrequency]
    field_simp [hq, hx, hπ]
  convert hh.congr' he using 1
  field_simp [hπ]
  simp only [I_sq]
  ring

lemma matched_first_schwarz_zero {w x : ℕ → ℂ} {N₀ : ℕ}
    (hm : HasOriginalMatchingData w x N₀)
    (p : ℕ → Fin 3 → PrefixSpace) (c : ℕ → PrefixSpace) (q : ℕ → Fin 3 → PrefixSpace)
    (hcy : ∀ᶠ n in atTop,
      IsActualSevenPieceCycle (x n) (upperEnergy (x n)) (p n) (c n) (q n)) :
    Tendsto (fun n => globalOriginalSchwarz (upperEnergy (firstReturnPoint x p c q n)))
      atTop (𝓝 0) := by
  have hflux := actual_seven_cycle_leading_flux hm p c q hcy
  obtain ⟨hX, hS, hXS⟩ := matched_first_return_scaled_limits hm p c q hcy hflux
  obtain ⟨_hNorm, hZero, hDomain⟩ := nearZeroInitial_of_scaled_limits windowScale
    (firstReturnPoint x p c q) (fun n => upperEnergy (firstReturnPoint x p c q n))
    secondEntranceEnergyCoefficient secondEntranceEnergyCoefficient_coordinates.2.2.1
    (lt_trans (by norm_num : (1 : ℝ) < 10) secondEntranceEnergyCoefficient_coordinates.2.2.2)
    windowScale_tendsto hX hS hXS nearZeroRadius_pos
  have hH : ∀ᶠ n in atTop, upperEnergy (firstReturnPoint x p c q n) ∈ upperParameterDomain :=
    hDomain.mono (fun _ hn => hn.parameter.1)
  have hWithin := tendsto_nhdsWithin_iff.mpr ⟨hZero, hH⟩
  have hh := (globalOriginalSchwarz_zero_normalized_upper.comp hWithin).mul hZero
  have he : ∀ᶠ n in atTop,
      (globalOriginalSchwarz (upperEnergy (firstReturnPoint x p c q n)) /
        upperEnergy (firstReturnPoint x p c q n)) * upperEnergy (firstReturnPoint x p c q n) =
          globalOriginalSchwarz (upperEnergy (firstReturnPoint x p c q n)) := by
    filter_upwards [hH] with n hn
    have hs : upperEnergy (firstReturnPoint x p c q n) ≠ 0 := by
      intro h
      have hi : 0 < (upperEnergy (firstReturnPoint x p c q n)).im := hn
      rw [h] at hi
      exact (lt_irrefl 0) hi
    exact div_mul_cancel₀ _ hs
  simpa only [mul_zero] using hh.congr' he

/-- This is the actual first-return slow clock, parametrized by original epsilon-plus time. -/
lemma normalized_clock_is_actual_slow_clock (x b : ℂ) (hb : b ≠ 0)
    (hs : upperEnergy b ∈ upperParameterDomain) (t : ℝ) :
    globalOriginalSchwarz (upperEnergy b) + originalFrequencyScale x b * (t : ℂ) =
      affineSchwarzClock (upperEnergy b) (b / (‖b‖ : ℂ))
        (‖x‖ / (2 * Real.pi * ‖b‖) * t) := by
  have hρ : (‖b‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hb)
  have hJ := globalOriginalJ_ne_zero hs
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  dsimp [affineSchwarzClock, flowProduct, originalFrequencyScale, actualBulkFrequency, actualQ]
  push_cast
  field_simp [hb, hρ, hJ, hπ]

theorem matched_first_clock_corridor {w x : ℕ → ℂ} {N₀ : ℕ}
    (hm : HasOriginalMatchingData w x N₀)
    (p : ℕ → Fin 3 → PrefixSpace) (c : ℕ → PrefixSpace) (q : ℕ → Fin 3 → PrefixSpace)
    (hcy : ∀ᶠ n in atTop,
      IsActualSevenPieceCycle (x n) (upperEnergy (x n)) (p n) (c n) (q n))
    {η : ℝ} (hη : 0 < η) :
    ∃ L : Set ℂ, IsCompact L ∧ L ⊆ schwarzImage ∧ IsCompact (schwarzInverse '' L) ∧
      (∀ w ∈ L, schwarzInverse w ∈ note9FullDomain ∧ ‖schwarzInverse w‖ < 5) ∧
      ∀ᶠ n in atTop, ∀ t ∈ Icc η (1 - η), firstReturnClock x p c q n t ∈ L := by
  have hA := matched_first_schwarz_zero hm p c q hcy
  have hV := frequency_scale_of_Q_ratio (matched_first_Q_ratio hm p c q hcy)
    (matched_original_inverse_direction hm p c q hcy)
  exact actual_corridor_of_affine_limits hA hV hη


/-- The same original producer has a genuine uniform middle-clock corridor.
Negative-Z phase and global actual-return continuation are not asserted here. -/
theorem exists_original_middle_clock_corridors :
    ∃ (ζ R a C K B P : ℝ) (w x : ℕ → ℂ) (N₀ : ℕ)
      (p : ℕ → Fin 3 → PrefixSpace) (c : ℕ → PrefixSpace)
      (q : ℕ → Fin 3 → PrefixSpace) (τ : ℕ → ℕ) (next : ℂ → ℂ) (f : ℕ → PrefixSpace),
      0 < ζ ∧ ζ ≤ 1 / 16 ∧ 0 < R ∧ 0 < a ∧ 0 < C ∧ 0 < K ∧ 0 < B ∧ 0 < P ∧
      IsCompact (fixedBulkCompact ζ) ∧ fixedBulkCompact ζ ⊆ compactReturnDomain ∧
      HasOriginalMatchingData w x N₀ ∧
      (∀ n : ℕ, ¬BulkInitialBudget ζ R (firstReturnPoint x p c q n) → τ n = 0) ∧
      (∀ᶠ n : ℕ in atTop,
        IsActualSevenPieceCycle (x n) (upperEnergy (x n)) (p n) (c n) (q n) ∧
        BulkInitialBudget ζ R (firstReturnPoint x p c q n) ∧
        IsActualFiniteBulkExit ζ (firstReturnPoint x p c q n) (τ n) ∧ 2 ≤ 1 + τ n ∧
        IsActualAdiabaticBlock ζ a C K B next (originalBulkPoint ζ x p c q τ n) (f n)) ∧
      Tendsto (fun n => ‖originalBulkPoint ζ x p c q τ n‖) atTop atTop ∧
      Tendsto (fun n => (originalBulkPoint ζ x p c q τ n).im) atTop atBot ∧
      Tendsto (fun n => bulkCenteredEnergyDefect ζ (firstReturnPoint x p c q n) (τ n))
        atTop (𝓝 0) ∧
      Tendsto (fun n => macroCount a ‖originalBulkPoint ζ x p c q τ n‖) atTop atTop ∧
      Tendsto (fun n => (macroCount a ‖originalBulkPoint ζ x p c q τ n‖ : ℝ) /
        ‖originalBulkPoint ζ x p c q τ n‖) atTop (𝓝 a) ∧
      Tendsto (fun n => correctedCompactQ (compactOrbit next (originalBulkPoint ζ x p c q τ n))
        (macroCount a ‖originalBulkPoint ζ x p c q τ n‖) -
          correctedCompactQ (compactOrbit next (originalBulkPoint ζ x p c q τ n)) 0)
        atTop (𝓝 0) ∧
      (∀ᶠ n : ℕ in atTop, ∀ k ≤ macroCount a ‖originalBulkPoint ζ x p c q τ n‖,
        ‖actualBulkSchwarzPhaseError next (originalBulkPoint ζ x p c q τ n) k‖ ≤
          P / ‖originalBulkPoint ζ x p c q τ n‖) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
        ∀ k ≤ macroCount a ‖originalBulkPoint ζ x p c q τ n‖,
          ‖actualBulkSchwarzPhaseError next (originalBulkPoint ζ x p c q τ n) k‖ < ε) ∧
      Tendsto (fun n => actualQ (originalBulkPoint ζ x p c q τ n) / x n)
        atTop (𝓝 (-24 / 5 : ℂ)) ∧
      Tendsto (fun n => actualBulkFrequency (originalBulkPoint ζ x p c q τ n) /
        originalEpsilon0 (x n)) atTop (𝓝 1) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
        ∀ k ≤ macroCount a ‖originalBulkPoint ζ x p c q τ n‖,
          ‖originalBulkSchwarzPhaseError next (originalBulkPoint ζ x p c q τ n) (x n) k‖ < ε) ∧
      Tendsto (fun n => globalOriginalSchwarz (upperEnergy (firstReturnPoint x p c q n)))
        atTop (𝓝 0) ∧
      Tendsto (fun n => originalFrequencyScale (x n) (originalBulkPoint ζ x p c q τ n))
        atTop (𝓝 1) ∧
      (∀ η : ℝ, 0 < η → η < 1 / 2 → ∃ L : Set ℂ,
        IsCompact L ∧ L ⊆ schwarzImage ∧ IsCompact (schwarzInverse '' L) ∧
        (∀ w ∈ L, schwarzInverse w ∈ note9FullDomain ∧ ‖schwarzInverse w‖ < 5) ∧
        (∃ δ H : ℝ, 0 < δ ∧ 0 < H ∧ ∀ w ∈ L,
          δ ≤ (schwarzInverse w).im ∧ (1 / 32 : ℝ) ≤ ‖globalOriginalJ (schwarzInverse w)‖ ∧
          ‖globalOriginalJ (schwarzInverse w)‖ ≤ H) ∧
        ∀ᶠ n : ℕ in atTop, ∀ t ∈ Icc η (1 - η), firstReturnClock x p c q n t ∈ L) := by
  obtain ⟨ζ, R, a, C, K, B, P, w, x, N₀, p, c, q, τ, next, f,
    hζ, hζsmall, hR, ha, hC, hK, hB, hP, hcompact, hsub, hm, hback,
    hparent, hNorm, hIm, hdefect, hcount, hratio, hQ, hphase, hphaseUniform,
    hOriginalQ, hFrequency, hOriginalPhase⟩ := exists_original_bulk_epsilon_phase_block
  have hcy := hparent.mono (fun _ hn => hn.1)
  have hZero := matched_first_schwarz_zero hm p c q hcy
  have hDir := matched_original_inverse_direction hm p c q hcy
  have hBulk := frequency_scale_of_Q_ratio hOriginalQ hDir
  refine ⟨ζ, R, a, C, K, B, P, w, x, N₀, p, c, q, τ, next, f,
    hζ, hζsmall, hR, ha, hC, hK, hB, hP, hcompact, hsub, hm, hback,
    hparent, hNorm, hIm, hdefect, hcount, hratio, hQ, hphase, hphaseUniform,
    hOriginalQ, hFrequency, hOriginalPhase, hZero, hBulk, ?_⟩
  intro η hη _hηhalf
  obtain ⟨L, hLc, hLD, hInvC, hInv, hPath⟩ := matched_first_clock_corridor hm p c q hcy hη
  exact ⟨L, hLc, hLD, hInvC, hInv, compact_inverse_period_bounds L hLc hLD, hPath⟩

end WP.Analysis.PainleveClockDomain
