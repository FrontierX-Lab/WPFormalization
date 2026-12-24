import Papers.WP.Proof.Analysis.Painleve.CCH.ActualCentralNegativePhaseCorridor

/-! The same original tuple supplies the central inverse-flow phase at its unchanged bulk scale. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace WP.Analysis.PainleveRealClockPhase
open Complex Set Filter Metric MeasureTheory
open PainleveGlobalSlowFlow PainleveClockDomain PainleveGlobalPeriods PainleveGlobalUnivalence
open PainleveUnboundedSchwarz PainleveSchwarzMiddle PainleveOriginalSchwarz PainleveCardano
open PainleveNote9FullDomain PainleveNativeElliptic PainleveOriginalBulkQ
open PainleveBulkSchwarzPhase PainleveBulkAdiabatic PainleveFiniteBulk PainleveCompactReturn
open PainleveNearZeroReturn PainlevePositivePrefix PainlevePositiveSuffix PainleveCriticalSegment
open PainleveInitialMatching PainleveEntranceSequence PainleveEntranceEnergy PainleveLogEntrance
open PainleveNativeEnergy PainleveNativeActual PainleveOriginalContour
open scoped _root_.Topology

def normalizedQDirection (b : ℂ) : ℂ := actualQ b / (‖actualQ b‖ : ℂ)

def rhoPeriodState (ρ : ℝ) (b w : ℂ) : ℂ :=
  actualQ b / ((ρ : ℂ) * globalOriginalJ (schwarzInverse w))

/-- The complex Q ratio and original x direction, not the norm of Q, fix its phase. -/
theorem Q_direction_of_original_limits {x b : ℕ → ℂ}
    (hQ : Tendsto (fun n => actualQ (b n) / x n) atTop (𝓝 (-24 / 5 : ℂ)))
    (hDir : Tendsto (fun n => (‖x n‖ : ℂ) / x n) atTop (𝓝 I)) :
    Tendsto (fun n => normalizedQDirection (b n)) atTop (𝓝 I) := by
  have hs := hQ.div hDir I_ne_zero
  have hScaled : Tendsto (fun n => actualQ (b n) / (‖x n‖ : ℂ)) atTop
      (𝓝 (24 * I / 5)) := by
    have he : ∀ᶠ n in atTop,
        (actualQ (b n) / x n) / ((‖x n‖ : ℂ) / x n) =
          actualQ (b n) / (‖x n‖ : ℂ) := by
      filter_upwards [hDir.eventually_ne I_ne_zero] with n hn
      have hx := (div_ne_zero_iff.mp hn).2
      field_simp [hx]
    have hval : (-24 / 5 : ℂ) / I = 24 * I / 5 := by
      apply (div_eq_iff I_ne_zero).mpr
      rw [show 24 * I / 5 * I = (24 / 5 : ℂ) * I ^ 2 by ring, I_sq]
      ring
    rw [hval] at hs
    exact hs.congr' he
  have hNorm := Complex.continuous_ofReal.continuousAt.tendsto.comp hScaled.norm
  have hh := hScaled.div hNorm (by norm_num : (‖24 * I / 5‖ : ℂ) ≠ 0)
  have he : ∀ᶠ n in atTop,
      (actualQ (b n) / (‖x n‖ : ℂ)) /
        (‖actualQ (b n) / (‖x n‖ : ℂ)‖ : ℂ) = normalizedQDirection (b n) := by
    filter_upwards [hDir.eventually_ne I_ne_zero] with n hn
    have hx := (div_ne_zero_iff.mp hn).2
    have hxn : (‖x n‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hx)
    rw [norm_div, norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    unfold normalizedQDirection
    push_cast
    field_simp
  convert hh.congr' he using 1
  norm_num
  ring

lemma rhoPeriodState_phase_factor {ρ : ℝ} (hρ : 0 < ρ) {b : ℂ} (hb : b ≠ 0)
    (hs : upperEnergy b ∈ upperParameterDomain) (w : ℂ) :
    rhoPeriodState ρ b w = ((‖actualQ b‖ / ρ : ℝ) : ℂ) *
      centralPhaseState (normalizedQDirection b) w := by
  have hq : actualQ b ≠ 0 := mul_ne_zero hb (globalOriginalJ_ne_zero hs)
  have hqn : (‖actualQ b‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hq)
  have hρn : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ.ne'
  unfold rhoPeriodState centralPhaseState normalizedQDirection
  push_cast
  field_simp

/-- A true period lower bound controls amplitude only after the independent negative phase. -/
lemma rhoPeriodState_negative {ρ γ : ℝ} (hρ : 0 < ρ) (hγ : 0 < γ)
    {b w : ℂ} (hb : b ≠ 0) (hs : upperEnergy b ∈ upperParameterDomain)
    (hScale : ρ ≤ 2 * ‖b‖)
    (hPhase : (centralPhaseState (normalizedQDirection b) w).im ≤ -γ) :
    (rhoPeriodState ρ b w).im ≤ -(γ / 64) := by
  have hJ := globalOriginalJ_norm_lower hs
  have hQnorm : ‖actualQ b‖ = ‖b‖ * ‖globalOriginalJ (upperEnergy b)‖ := by
    rw [actualQ, norm_mul]
  have hAmp : (1 / 64 : ℝ) ≤ ‖actualQ b‖ / ρ := by
    apply (le_div_iff₀ hρ).mpr
    rw [hQnorm]
    nlinarith [mul_le_mul_of_nonneg_left hJ (norm_nonneg b)]
  rw [rhoPeriodState_phase_factor hρ hb hs w]
  simp only [mul_im, ofReal_re, ofReal_im, zero_mul, add_zero]
  have hh := mul_le_mul_of_nonneg_left hPhase (hAmp.trans' (by norm_num : (0 : ℝ) ≤ 1 / 64))
  nlinarith

lemma normalized_clock_at_scale (x b : ℂ) {ρ : ℝ} (hρ : 0 < ρ) (hb : b ≠ 0)
    (hs : upperEnergy b ∈ upperParameterDomain) (t : ℝ) :
    globalOriginalSchwarz (upperEnergy b) + originalFrequencyScale x b * (t : ℂ) =
      affineSchwarzClock (upperEnergy b) (b / (ρ : ℂ))
        (‖x‖ / (2 * Real.pi * ρ) * t) := by
  have hρn : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ.ne'
  have hJ := globalOriginalJ_ne_zero hs
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  dsimp [affineSchwarzClock, flowProduct, originalFrequencyScale, actualBulkFrequency, actualQ]
  push_cast
  field_simp [hb, hρn, hJ, hπ]

/-- The genuine first-return inverse slow state keeps the old bulk rho. -/
lemma rhoPeriodState_is_inverseSlowZ (x b : ℂ) {ρ : ℝ} (hρ : 0 < ρ) (hb : b ≠ 0)
    (hs : upperEnergy b ∈ upperParameterDomain) (t : ℝ) :
    rhoPeriodState ρ b (globalOriginalSchwarz (upperEnergy b) +
        originalFrequencyScale x b * (t : ℂ)) =
      inverseSlowZ (upperEnergy b) (b / (ρ : ℂ)) (‖x‖ / (2 * Real.pi * ρ) * t) := by
  rw [normalized_clock_at_scale x b hρ hb hs t]
  dsimp [rhoPeriodState, inverseSlowZ, inverseSlowS, flowProduct, actualQ]
  ring

/-- The clock corridor and negative guard are derived. Actual continuation is separate. -/
theorem matched_first_central_phase {w x : ℕ → ℂ} {N₀ : ℕ}
    (hm : HasOriginalMatchingData w x N₀)
    (p : ℕ → Fin 3 → PrefixSpace) (c : ℕ → PrefixSpace) (q : ℕ → Fin 3 → PrefixSpace)
    (hcy : ∀ᶠ n in atTop,
      IsActualSevenPieceCycle (x n) (upperEnergy (x n)) (p n) (c n) (q n))
    (ρ : ℕ → ℝ)
    (hScale : ∀ᶠ n in atTop, 0 < ρ n ∧ ρ n ≤ 2 * ‖firstReturnPoint x p c q n‖ ∧
      upperEnergy (firstReturnPoint x p c q n) ∈ upperParameterDomain) :
    ∃ r c₀ γ : ℝ, 0 < r ∧ r < 1 / 4 ∧ 0 < c₀ ∧ 0 < γ ∧
      ∃ L : Set ℂ, IsCompact L ∧ L ⊆ schwarzImage ∧ IsCompact (schwarzInverse '' L) ∧
      (∀ v ∈ L, schwarzInverse v ∈ note9FullDomain ∧ ‖schwarzInverse v‖ < 5 ∧
        (globalOriginalJ (schwarzInverse v)).re ≤ -c₀) ∧
      ∀ᶠ n in atTop, ∀ t ∈ Icc (1 / 2 - r / 2) (1 / 2 + r / 2),
        firstReturnClock x p c q n t ∈ L ∧
        (rhoPeriodState (ρ n) (firstReturnPoint x p c q n)
          (firstReturnClock x p c q n t)).im ≤ -(γ / 64) := by
  obtain ⟨r, c₀, γ, hr, hr4, hc₀, hγ, L, hLc, hLD, hTube, hInvC, hInv⟩ :=
    exists_central_negative_phase_corridor
  have hDir := Q_direction_of_original_limits (matched_first_Q_ratio hm p c q hcy)
    (matched_original_inverse_direction hm p c q hcy)
  have hA := matched_first_schwarz_zero hm p c q hcy
  have hV := frequency_scale_of_Q_ratio (matched_first_Q_ratio hm p c q hcy)
    (matched_original_inverse_direction hm p c q hcy)
  have hErr : Tendsto (fun n => ‖globalOriginalSchwarz
      (upperEnergy (firstReturnPoint x p c q n))‖ +
      ‖originalFrequencyScale (x n) (firstReturnPoint x p c q n) - 1‖) atTop (𝓝 0) := by
    simpa only [norm_zero, sub_self, add_zero] using
      hA.norm.add (hV.sub_const 1).norm
  have hDirErr : Tendsto (fun n => ‖normalizedQDirection (firstReturnPoint x p c q n) - I‖)
      atTop (𝓝 0) := by simpa only [sub_self, norm_zero] using (hDir.sub_const I).norm
  refine ⟨r, c₀, γ, hr, hr4, hc₀, hγ, L, hLc, hLD, hInvC,
    fun v hv => ⟨(hInv v hv).1, (hInv v hv).2.1, (hInv v hv).2.2.1⟩, ?_⟩
  filter_upwards [hScale, hErr.eventually_le_const (half_pos hr),
    hDirErr.eventually_le_const hr] with n hn hEn hDn
  intro t ht
  have ht' : t ∈ Icc (1 / 4 : ℝ) (1 - 1 / 4) := by
    constructor <;> linarith [ht.1, ht.2]
  have hPath := hTube t ht (firstReturnClock x p c q n t)
    ((affine_clock_uniform_error (by norm_num) ht' _ _).trans hEn)
  have hb : firstReturnPoint x p c q n ≠ 0 := by
    intro he
    rw [he, norm_zero, mul_zero] at hn
    linarith [hn.1, hn.2.1]
  exact ⟨hPath, rhoPeriodState_negative hn.1 hγ hb hn.2.2 hn.2.1
    ((hInv _ hPath).2.2.2 _ hDn)⟩

/-- One original producer is consumed once. The old actual block and return indices stay literal.
The new central window concerns the proved inverse model, not yet whole-middle actual returns. -/
theorem exists_original_central_negative_phase :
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
      Tendsto (fun n => normalizedQDirection (firstReturnPoint x p c q n)) atTop (𝓝 I) ∧
      Tendsto (fun n => normalizedQDirection (originalBulkPoint ζ x p c q τ n))
        atTop (𝓝 I) ∧
      (∃ r c₀ γ : ℝ, 0 < r ∧ r < 1 / 4 ∧ 0 < c₀ ∧ 0 < γ ∧
        ∃ L : Set ℂ, IsCompact L ∧ L ⊆ schwarzImage ∧ IsCompact (schwarzInverse '' L) ∧
        (∀ v ∈ L, schwarzInverse v ∈ note9FullDomain ∧ ‖schwarzInverse v‖ < 5 ∧
          (globalOriginalJ (schwarzInverse v)).re ≤ -c₀) ∧
        ∀ᶠ n in atTop, ∀ t ∈ Icc (1 / 2 - r / 2) (1 / 2 + r / 2),
          firstReturnClock x p c q n t ∈ L ∧
          (rhoPeriodState ‖originalBulkPoint ζ x p c q τ n‖ (firstReturnPoint x p c q n)
            (firstReturnClock x p c q n t)).im ≤ -(γ / 64)) := by
  obtain ⟨ζ, R, a, C, K, B, P, w, x, N₀, p, c, q, τ, next, f,
    hζ, hζsmall, hR, ha, hC, hK, hB, hP, hcompact, hsub, hm, hback,
    hparent, hNorm, hIm, hdefect, hcount, hratio, hQ, hphase, hphaseUniform,
    hOriginalQ, hFrequency, hOriginalPhase⟩ := exists_original_bulk_epsilon_phase_block
  have hcy := hparent.mono (fun _ hn => hn.1)
  have hDir := matched_original_inverse_direction hm p c q hcy
  have hFirstDir := Q_direction_of_original_limits (matched_first_Q_ratio hm p c q hcy) hDir
  have hBulkDir := Q_direction_of_original_limits hOriginalQ hDir
  have hScale : ∀ᶠ n in atTop,
      0 < ‖originalBulkPoint ζ x p c q τ n‖ ∧
      ‖originalBulkPoint ζ x p c q τ n‖ ≤ 2 * ‖firstReturnPoint x p c q n‖ ∧
      upperEnergy (firstReturnPoint x p c q n) ∈ upperParameterDomain := by
    filter_upwards [hparent, hNorm.eventually_gt_atTop 0] with n hn hρ
    have hBudget := hn.2.1
    have hExit := hn.2.2.1
    have hUpper := hExit.2.2.2.2.2.2.2.1
    have hs : 0 < (upperEnergy (firstReturnPoint x p c q n)).im := by
      have hh := hBudget.2.2.2.2.2.1
      by_contra! hp
      have hnon := mul_nonpos_of_nonneg_of_nonpos (norm_nonneg (firstReturnPoint x p c q n)) hp
      change 3 ≤ ‖firstReturnPoint x p c q n‖ *
        (upperEnergy (firstReturnPoint x p c q n)).im at hh
      linarith
    exact ⟨hρ, hUpper, hs⟩
  refine ⟨ζ, R, a, C, K, B, P, w, x, N₀, p, c, q, τ, next, f,
    hζ, hζsmall, hR, ha, hC, hK, hB, hP, hcompact, hsub, hm, hback,
    hparent, hNorm, hIm, hdefect, hcount, hratio, hQ, hphase, hphaseUniform,
    hOriginalQ, hFrequency, hOriginalPhase, hFirstDir, hBulkDir, ?_⟩
  exact matched_first_central_phase hm p c q hcy
    (fun n => ‖originalBulkPoint ζ x p c q τ n‖) hScale

end WP.Analysis.PainleveRealClockPhase
