import Papers.WP.Proof.Analysis.Painleve.CCH.ActualOriginalBulkQMatching

/-! Original-x normalization by a same-trajectory small-height split. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace WP.Analysis.PainleveOriginalBulkQ
open Complex Set Filter Metric MeasureTheory Finset
open PainleveBulkAdiabatic PainleveBulkSchwarzPhase PainleveGlobalPeriods
open PainleveFiniteBulk PainleveCompactReturn PainleveNearZeroReturn
open PainlevePositivePrefix PainlevePositiveSuffix PainleveCriticalSegment
open PainleveNativeElliptic PainleveNote9FullDomain PainleveOriginalSchwarz
open PainleveNativeEnergy PainleveNativeActual PainleveOriginalContour
open PainleveInitialMatching PainleveEntranceSequence PainleveEntranceEnergy PainleveLogEntrance
open scoped _root_.Topology

def passageCompact (η ζ : ℝ) : Set ℂ :=
  {s | η ≤ s.im ∧ s.im ≤ 2 * ζ ∧ |s.re| ≤ s.im}

lemma passageCompact_isCompact (η ζ : ℝ) : IsCompact (passageCompact η ζ) := by
  have hc : IsClosed (passageCompact η ζ) :=
    (isClosed_le continuous_const Complex.continuous_im).inter
      ((isClosed_le Complex.continuous_im continuous_const).inter
        (isClosed_le Complex.continuous_re.abs Complex.continuous_im))
  apply (isCompact_closedBall (0 : ℂ) (4 * ζ)).of_isClosed_subset hc
  intro s hs
  rw [mem_closedBall, dist_zero_right]
  exact (complex_cone_norm hs.2.2).trans (by linarith [hs.2.1])

lemma passageCompact_subset {η ζ : ℝ} (hη : 0 < η) (hζ : ζ ≤ 1 / 16) :
    passageCompact η ζ ⊆ compactReturnDomain := by
  intro s hs
  refine ⟨hη.trans_le hs.1, ?_⟩
  have hh := complex_cone_norm hs.2.2
  linarith [hs.2.1]

lemma passageCompact_separated {η ζ : ℝ} {s : ℂ} (hs : s ∈ passageCompact η ζ) :
    η ≤ ‖s‖ := hs.1.trans (Complex.im_le_norm _)

lemma early_Q_relative_bound {x y : ℂ} {b e : ℝ} (hx : 0 < ‖x‖)
    (hb : 0 ≤ b) (_he : 0 ≤ e) (he1 : e ≤ 1) (hd : ‖y - x‖ ≤ b * ‖x‖)
    (hjx : ‖globalOriginalJ (upperEnergy x) - (-24 / 5 : ℂ)‖ ≤ e)
    (hjy : ‖globalOriginalJ (upperEnergy y) - (-24 / 5 : ℂ)‖ ≤ e) :
    ‖actualQ y - actualQ x‖ / ‖x‖ ≤ 6 * b + 2 * e := by
  let Jx := globalOriginalJ (upperEnergy x)
  let Jy := globalOriginalJ (upperEnergy y)
  have hj : ‖Jy‖ ≤ 6 := by
    have hh := norm_sub_norm_le Jy (-24 / 5 : ℂ)
    norm_num only [norm_neg, norm_div, norm_ofNat] at hh
    linarith
  have hdiff : ‖Jy - Jx‖ ≤ 2 * e := by
    have hh := (norm_sub_le (Jy - (-24 / 5 : ℂ)) (Jx - (-24 / 5 : ℂ))).trans
      (add_le_add hjy hjx)
    have heq : (Jy - (-24 / 5 : ℂ)) - (Jx - (-24 / 5 : ℂ)) = Jy - Jx := by ring
    rw [heq] at hh
    exact hh.trans_eq (by ring)
  have hidentity : actualQ y - actualQ x = (y - x) * Jy + x * (Jy - Jx) := by
    unfold actualQ Jx Jy
    ring
  apply (div_le_iff₀ hx).mpr
  rw [hidentity]
  calc
    _ ≤ ‖y - x‖ * ‖Jy‖ + ‖x‖ * ‖Jy - Jx‖ := by
      simpa only [norm_mul] using norm_add_le ((y - x) * Jy) (x * (Jy - Jx))
    _ ≤ (b * ‖x‖) * 6 + ‖x‖ * (2 * e) := by gcongr
    _ = _ := by ring

lemma scaled_log_budget_tendsto (A : ℝ) :
    Tendsto (fun ρ : ℝ => A * nearZeroLog (2 * ρ) / ρ) atTop (𝓝 0) := by
  have hh := (nearZeroLog_div_tendsto.comp
    (tendsto_id.atTop_mul_const (by norm_num : (0 : ℝ) < 2))).const_mul (2 * A)
  have he : ∀ᶠ ρ : ℝ in atTop,
      (2 * A) * (nearZeroLog (ρ * 2) / (ρ * 2)) = A * nearZeroLog (2 * ρ) / ρ := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with ρ hρ
    rw [mul_comm ρ 2]
    field_simp
  simpa only [mul_zero] using hh.congr' he

/-- The late part is a true sum of the derived compact Q errors on the SAME actual orbit. -/
lemma late_Q_relative_bound {ζ η C R : ℝ} {x : ℂ} {τ j : ℕ}
    (hζ : 0 < ζ) (_hη : 0 < η) (hC : 0 ≤ C)
    (hρ : 2 ≤ ‖x‖) (hρR : 2 * R ≤ ‖x‖) (hρH : 2 / ζ ≤ ‖x‖)
    (he : IsActualFiniteBulkExit ζ x τ) (hjτ : j ≤ τ)
    (hcut : ∀ k, j ≤ k → k ≤ τ → η ≤ (bulkOrbitEnergy ζ x k).im)
    (hdrift : ∀ u v : ℂ, ActualBulkStep u v → upperEnergy u ∈ passageCompact η ζ → R ≤ ‖u‖ →
      ‖actualQ v - actualQ u‖ ≤ C * nearZeroLog ‖u‖ / ‖u‖) :
    ‖actualQ (bulkOrbit ζ x τ) - actualQ (bulkOrbit ζ x j)‖ / ‖x‖ ≤
      4 * ζ * C * nearZeroLog (2 * ‖x‖) / ‖x‖ := by
  have hp : 0 < ‖x‖ := by linarith
  let m := τ - j
  let Z := fun k : ℕ => actualQ (bulkOrbit ζ x (j + k))
  let M := 2 * C * nearZeroLog (2 * ‖x‖) / ‖x‖
  have hlog : 0 ≤ nearZeroLog (2 * ‖x‖) :=
    (nearZeroLog_ge_one (by linarith)).trans' (by norm_num)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hstep (k : ℕ) (hk : k < m) : ‖Z (k + 1) - Z k‖ ≤ M := by
    have hi : j + k < τ := by dsimp [m] at hk; omega
    have hn := exit_norm_bounds he hi.le
    have hu : 0 < ‖bulkOrbit ζ x (j + k)‖ := (by linarith : (0 : ℝ) < ‖x‖ / 2).trans_le hn.1
    have hs : upperEnergy (bulkOrbit ζ x (j + k)) ∈ passageCompact η ζ :=
      ⟨hcut _ (by omega) hi.le, exit_energy_upper hζ he hi.le,
        (exit_admissible he hi.le).1.2.2.1⟩
    have hR : R ≤ ‖bulkOrbit ζ x (j + k)‖ := by linarith [hn.1]
    have hh := hdrift _ _ (he.2.2.1 _ hi).2.2 hs hR
    change ‖Z (k + 1) - Z k‖ ≤ M
    change ‖actualQ (bulkOrbit ζ x (j + (k + 1))) -
      actualQ (bulkOrbit ζ x (j + k))‖ ≤ M
    rw [show j + (k + 1) = (j + k) + 1 by omega]
    apply hh.trans
    have hL : nearZeroLog ‖bulkOrbit ζ x (j + k)‖ ≤ nearZeroLog (2 * ‖x‖) :=
      by simpa only [nearZeroLog, add_comm] using
        add_le_add_left (Real.log_le_log hu hn.2) 1
    calc
      _ ≤ C * nearZeroLog (2 * ‖x‖) / ‖bulkOrbit ζ x (j + k)‖ := by gcongr
      _ ≤ C * nearZeroLog (2 * ‖x‖) / (‖x‖ / 2) := by gcongr; exact hn.1
      _ = M := by dsimp [M]; ring
  have hm : (m : ℝ) ≤ 2 * ζ * ‖x‖ :=
    (Nat.cast_le.mpr (Nat.sub_le τ j)).trans
      ((Nat.cast_le.mpr he.2.1).trans (bulkHorizon_bounds hζ hρH).2.2)
  have hsum := (cumulative_step_norm Z m).trans
    ((sum_le_sum (fun k hk => hstep k (mem_range.mp hk))).trans_eq
      (by simp : (∑ _k ∈ range m, M) = (m : ℝ) * M))
  have hfinite : ‖actualQ (bulkOrbit ζ x τ) - actualQ (bulkOrbit ζ x j)‖ ≤
      4 * ζ * C * nearZeroLog (2 * ‖x‖) := by
    have heq : j + m = τ := by dsimp [m]; omega
    simpa only [Z, heq, Nat.add_zero] using hsum.trans
      ((mul_le_mul_of_nonneg_right hm hM).trans_eq (by dsimp [M]; field_simp; ring))
  exact div_le_div_of_nonneg_right hfinite hp.le


/-- The entire SAME finite passage has vanishing relative Q defect, without a Q-matching premise. -/
theorem actual_passage_Q_relative {ζ : ℝ} (hζ : 0 < ζ) (hζsmall : ζ ≤ 1 / 16)
    (X : ℕ → ℂ) (τ : ℕ → ℕ) (hNorm : Tendsto (fun n => ‖X n‖) atTop atTop)
    (hsZero : Tendsto (fun n => upperEnergy (X n)) atTop (𝓝 0))
    (hSeed : ∀ᶠ n in atTop, 3 ≤ ‖X n‖ * (upperEnergy (X n)).im)
    (hExit : ∀ᶠ n in atTop, IsActualFiniteBulkExit ζ (X n) (τ n)) :
    Tendsto (fun n => (actualQ (bulkOrbit ζ (X n) (τ n)) - actualQ (X n)) / X n)
      atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let e := min 1 (ε / 16)
  have he : 0 < e := lt_min (by norm_num) (by positivity)
  have he1 : e ≤ 1 := min_le_left _ _
  have heε : e ≤ ε / 16 := min_le_right _ _
  obtain ⟨ηJ, hηJ, hPeriod⟩ := exists_bulk_period_accuracy e he
  have hnb : {η : ℝ | earlyRelativeBudget η < ε / 24} ∈ 𝓝 (0 : ℝ) :=
    earlyRelativeBudget_zero.eventually_lt_const (by positivity)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hnb
  let η := min ζ (min (ηJ / 4) (δ / 2))
  have hη : 0 < η := lt_min hζ (lt_min (by positivity) (by positivity))
  have hηζ : η ≤ ζ := min_le_left _ _
  have hηJ4 : η ≤ ηJ / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hηδ : η ≤ δ / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have h4 : 4 * η ≤ ηJ := by linarith
  have hBudgetSmall : earlyRelativeBudget η < ε / 24 := by
    apply hball
    rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos hη]
    linarith
  obtain ⟨C, R, hC, _hR, hdrift⟩ := exists_actual_Q_drift_on_compact
    (passageCompact η ζ) (passageCompact_isCompact η ζ)
    (passageCompact_subset hη hζsmall) η hη (fun _ hs => passageCompact_separated hs)
  have hLate := (scaled_log_budget_tendsto (4 * ζ * C)).comp hNorm
  have hSmall := hsZero.norm.eventually_le_const
    (by simpa only [norm_zero] using div_pos hη (by norm_num : (0 : ℝ) < 4))
  filter_upwards [hExit, hSeed, hSmall, hNorm.eventually_ge_atTop 2,
    hNorm.eventually_ge_atTop (2 * R), hNorm.eventually_ge_atTop (2 / ζ),
    hNorm.eventually_ge_atTop (80 / η),
    hLate.eventually_lt_const (by positivity : (0 : ℝ) < ε / 4)]
    with n hn hseed hsmall h2 h2R hH h80 hLateSmall
  have hp : 0 < ‖X n‖ := by linarith
  obtain ⟨j, hj, _hjCount, hjNorm, hjDisp, hjLate⟩ :=
    exists_same_passage_small_cut hη hηζ hp h80 hseed hsmall hn
  have hxA : BulkAdmissible (X n) := by
    simpa only [bulkOrbit_zero] using exit_admissible hn (Nat.zero_le (τ n))
  have hyA := exit_admissible hn hj
  have hxD := (hxA.1.mono bulk_constants_spec.2.1).fullDomain
  have hyD := (hyA.1.mono bulk_constants_spec.2.1).fullDomain
  have hJx : ‖globalOriginalJ (upperEnergy (X n)) - (-24 / 5 : ℂ)‖ ≤ e := by
    rw [(globalOriginal_pair_eq_local hxD).1]
    exact hPeriod _ hxA.1.parameter.1 (hsmall.trans (by linarith))
  have hJy : ‖globalOriginalJ (upperEnergy (bulkOrbit ζ (X n) j)) - (-24 / 5 : ℂ)‖ ≤ e := by
    rw [(globalOriginal_pair_eq_local hyD).1]
    exact hPeriod _ hyA.1.parameter.1 (hjNorm.trans h4)
  have hEarly := early_Q_relative_bound hp
    (show 0 ≤ earlyRelativeBudget η by unfold earlyRelativeBudget; positivity)
    he.le he1 hjDisp hJx hJy
  have hLateBound := late_Q_relative_bound hζ hη hC.le h2 h2R hH hn hj hjLate hdrift
  have hTotal : ‖actualQ (bulkOrbit ζ (X n) (τ n)) - actualQ (X n)‖ ≤
      ‖actualQ (bulkOrbit ζ (X n) (τ n)) - actualQ (bulkOrbit ζ (X n) j)‖ +
        ‖actualQ (bulkOrbit ζ (X n) j) - actualQ (X n)‖ := by
    have hh := norm_add_le
      (actualQ (bulkOrbit ζ (X n) (τ n)) - actualQ (bulkOrbit ζ (X n) j))
      (actualQ (bulkOrbit ζ (X n) j) - actualQ (X n))
    simpa only [sub_add_sub_cancel] using hh
  have hAll : ‖actualQ (bulkOrbit ζ (X n) (τ n)) - actualQ (X n)‖ / ‖X n‖ ≤
      4 * ζ * C * nearZeroLog (2 * ‖X n‖) / ‖X n‖ + (6 * earlyRelativeBudget η + 2 * e) := by
    apply (div_le_div_of_nonneg_right hTotal hp.le).trans
    rw [add_div]
    exact add_le_add hLateBound hEarly
  rw [dist_zero_right, norm_div]
  change 4 * ζ * C * nearZeroLog (2 * ‖X n‖) / ‖X n‖ < ε / 4 at hLateSmall
  exact hAll.trans_lt (by linarith only [hLateSmall, hBudgetSmall, heε, hε])

/-- Target A for ANY original matching tuple and its SAME actual finite bulk exit. -/
theorem matched_actual_bulk_Q_ratio {w x : ℕ → ℂ} {N₀ : ℕ}
    (hm : HasOriginalMatchingData w x N₀)
    (p : ℕ → Fin 3 → PrefixSpace) (c : ℕ → PrefixSpace) (q : ℕ → Fin 3 → PrefixSpace)
    {ζ R : ℝ} (hζ : 0 < ζ) (hζsmall : ζ ≤ 1 / 16) (τ : ℕ → ℕ)
    (hcy : ∀ᶠ n in atTop,
      IsActualSevenPieceCycle (x n) (upperEnergy (x n)) (p n) (c n) (q n))
    (hBudget : ∀ᶠ n in atTop, BulkInitialBudget ζ R (firstReturnPoint x p c q n))
    (hExit : ∀ᶠ n in atTop, IsActualFiniteBulkExit ζ (firstReturnPoint x p c q n) (τ n)) :
    Tendsto (fun n => actualQ (originalBulkPoint ζ x p c q τ n) / x n)
      atTop (𝓝 (-24 / 5 : ℂ)) := by
  have hflux := actual_seven_cycle_leading_flux hm p c q hcy
  obtain ⟨hXScale, hSScale, hXS⟩ := matched_first_return_scaled_limits hm p c q hcy hflux
  obtain ⟨hNorm, hsZero, _hdom⟩ := nearZeroInitial_of_scaled_limits windowScale
    (firstReturnPoint x p c q) (fun n => upperEnergy (firstReturnPoint x p c q n))
    secondEntranceEnergyCoefficient secondEntranceEnergyCoefficient_coordinates.2.2.1
    (lt_trans (by norm_num : (1 : ℝ) < 10) secondEntranceEnergyCoefficient_coordinates.2.2.2)
    windowScale_tendsto hXScale hSScale hXS nearZeroRadius_pos
  have hSeed : ∀ᶠ n in atTop,
      3 ≤ ‖firstReturnPoint x p c q n‖ * (upperEnergy (firstReturnPoint x p c q n)).im :=
    hBudget.mono (fun _ hn => hn.2.2.2.2.2.1)
  have hDiff := actual_passage_Q_relative hζ hζsmall (firstReturnPoint x p c q) τ
    hNorm hsZero hSeed hExit
  have hRel := matched_first_return_relative hm p c q hcy
  have hInitial := matched_first_Q_ratio hm p c q hcy
  have hh := (hDiff.mul hRel).add hInitial
  have heq : ∀ᶠ n in atTop,
      ((actualQ (bulkOrbit ζ (firstReturnPoint x p c q n) (τ n)) -
          actualQ (firstReturnPoint x p c q n)) / firstReturnPoint x p c q n) *
        (firstReturnPoint x p c q n / x n) + actualQ (firstReturnPoint x p c q n) / x n =
        actualQ (originalBulkPoint ζ x p c q τ n) / x n := by
    filter_upwards [hNorm.eventually_gt_atTop 0, hm.2.2.2.2.2.1.eventually_gt_atTop 0]
      with n hn hx
    have hfn := norm_pos_iff.mp hn
    have hxn := norm_pos_iff.mp hx
    unfold originalBulkPoint
    field_simp [hfn, hxn]
    ring
  simpa only [zero_mul, zero_add] using hh.congr' heq

/-- The original entrance epsilon, with its complex sign and phase unchanged. -/
def originalEpsilon0 (x : ℂ) : ℂ := -2 * (Real.pi : ℂ) * I / x

/-- The old finite-block clock coefficient at its original actual bulk point. -/
def actualBulkFrequency (b : ℂ) : ℂ := 48 * (Real.pi : ℂ) * I / (5 * actualQ b)

lemma frequency_normalization_identity (b x : ℂ) :
    actualBulkFrequency b / originalEpsilon0 x = (-24 / 5 : ℂ) / (actualQ b / x) := by
  by_cases hx : x = 0
  · simp [originalEpsilon0, hx]
  by_cases hQ : actualQ b = 0
  · simp [actualBulkFrequency, hQ]
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  dsimp [actualBulkFrequency, originalEpsilon0]
  field_simp [hx, hQ, hπ, Complex.I_ne_zero]
  ring

/-- Target A genuinely yields the original epsilon0 frequency, not epsilonPlus or its norm. -/
theorem matched_actual_bulk_frequency_ratio {w x : ℕ → ℂ} {N₀ : ℕ}
    (hm : HasOriginalMatchingData w x N₀)
    (p : ℕ → Fin 3 → PrefixSpace) (c : ℕ → PrefixSpace) (q : ℕ → Fin 3 → PrefixSpace)
    {ζ R : ℝ} (hζ : 0 < ζ) (hζsmall : ζ ≤ 1 / 16) (τ : ℕ → ℕ)
    (hcy : ∀ᶠ n in atTop,
      IsActualSevenPieceCycle (x n) (upperEnergy (x n)) (p n) (c n) (q n))
    (hBudget : ∀ᶠ n in atTop, BulkInitialBudget ζ R (firstReturnPoint x p c q n))
    (hExit : ∀ᶠ n in atTop, IsActualFiniteBulkExit ζ (firstReturnPoint x p c q n) (τ n)) :
    Tendsto (fun n => actualBulkFrequency (originalBulkPoint ζ x p c q τ n) /
      originalEpsilon0 (x n)) atTop (𝓝 1) := by
  have hQ := matched_actual_bulk_Q_ratio hm p c q hζ hζsmall τ hcy hBudget hExit
  have hh := (tendsto_const_nhds (x := (-24 / 5 : ℂ))).div hQ
    (by norm_num : (-24 / 5 : ℂ) ≠ 0)
  have heq : ∀ᶠ n in atTop,
      (-24 / 5 : ℂ) / (actualQ (originalBulkPoint ζ x p c q τ n) / x n) =
        actualBulkFrequency (originalBulkPoint ζ x p c q τ n) / originalEpsilon0 (x n) :=
    Eventually.of_forall (fun _ => (frequency_normalization_identity _ _).symm)
  simpa only [div_self (by norm_num : (-24 / 5 : ℂ) ≠ 0)] using hh.congr' heq


/-- Original-clock phase error at the SAME bulk point and return index. -/
def originalBulkSchwarzPhaseError (next : ℂ → ℂ) (b x : ℂ) (k : ℕ) : ℂ :=
  globalOriginalSchwarz (upperEnergy (compactOrbit next b k)) -
    globalOriginalSchwarz (upperEnergy b) - originalEpsilon0 x * (k : ℂ)

lemma original_clock_phase_comparison {a : ℝ} (ha : 0 < a)
    {next : ℂ → ℂ} {b x : ℂ} (hx : 0 < ‖x‖) (hb : ‖b‖ ≤ 4 * ‖x‖)
    {k : ℕ} (hk : k ≤ macroCount a ‖b‖) :
    ‖originalBulkSchwarzPhaseError next b x k‖ ≤
      ‖actualBulkSchwarzPhaseError next b k‖ +
        (8 * Real.pi * a) * ‖actualBulkFrequency b / originalEpsilon0 x - 1‖ := by
  have hxn : x ≠ 0 := norm_pos_iff.mp hx
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have heps : originalEpsilon0 x ≠ 0 := by
    unfold originalEpsilon0
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hπ) I_ne_zero) hxn
  have hkn : (k : ℝ) ≤ 4 * a * ‖x‖ := by
    have hh := (Nat.cast_le.mpr hk).trans
      (Nat.floor_le (mul_nonneg ha.le (norm_nonneg b)))
    exact hh.trans (by nlinarith [mul_le_mul_of_nonneg_left hb ha.le])
  have hclock : ‖originalEpsilon0 x‖ * (k : ℝ) ≤ 8 * Real.pi * a := by
    have hn : ‖originalEpsilon0 x‖ = 2 * Real.pi / ‖x‖ := by
      simp only [originalEpsilon0, norm_div, norm_mul, norm_neg, norm_ofNat,
        norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, norm_I, mul_one]
    rw [hn]
    calc
      _ ≤ (2 * Real.pi / ‖x‖) * (4 * a * ‖x‖) :=
        mul_le_mul_of_nonneg_left hkn (by positivity)
      _ = _ := by field_simp; ring
  have hf : actualBulkFrequency b - originalEpsilon0 x =
      (actualBulkFrequency b / originalEpsilon0 x - 1) * originalEpsilon0 x := by
    field_simp
  have hi : originalBulkSchwarzPhaseError next b x k =
      actualBulkSchwarzPhaseError next b k +
        (actualBulkFrequency b - originalEpsilon0 x) * (k : ℂ) := by
    dsimp [originalBulkSchwarzPhaseError, actualBulkSchwarzPhaseError, actualBulkFrequency, actualQ]
    ring
  rw [hi]
  apply (norm_add_le _ _).trans
  apply add_le_add le_rfl
  rw [hf, norm_mul, norm_mul, Complex.norm_natCast]
  calc
    _ = ‖actualBulkFrequency b / originalEpsilon0 x - 1‖ *
        (‖originalEpsilon0 x‖ * (k : ℝ)) := by ring
    _ ≤ ‖actualBulkFrequency b / originalEpsilon0 x - 1‖ * (8 * Real.pi * a) :=
      mul_le_mul_of_nonneg_left hclock (norm_nonneg _)
    _ = _ := by ring

/-- The proved original epsilon coefficient controls the entire original macroscopic block. -/
theorem matched_original_bulk_phase_uniform {w x : ℕ → ℂ} {N₀ : ℕ}
    (hm : HasOriginalMatchingData w x N₀)
    (p : ℕ → Fin 3 → PrefixSpace) (c : ℕ → PrefixSpace) (q : ℕ → Fin 3 → PrefixSpace)
    {ζ R a : ℝ} (hζ : 0 < ζ) (hζsmall : ζ ≤ 1 / 16) (ha : 0 < a)
    (τ : ℕ → ℕ) (next : ℂ → ℂ)
    (hcy : ∀ᶠ n in atTop,
      IsActualSevenPieceCycle (x n) (upperEnergy (x n)) (p n) (c n) (q n))
    (hBudget : ∀ᶠ n in atTop, BulkInitialBudget ζ R (firstReturnPoint x p c q n))
    (hExit : ∀ᶠ n in atTop, IsActualFiniteBulkExit ζ (firstReturnPoint x p c q n) (τ n))
    (hPhase : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      ∀ k ≤ macroCount a ‖originalBulkPoint ζ x p c q τ n‖,
        ‖actualBulkSchwarzPhaseError next (originalBulkPoint ζ x p c q τ n) k‖ < ε) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      ∀ k ≤ macroCount a ‖originalBulkPoint ζ x p c q τ n‖,
        ‖originalBulkSchwarzPhaseError next (originalBulkPoint ζ x p c q τ n) (x n) k‖ < ε := by
  have hRel := (matched_first_return_relative hm p c q hcy).norm
  have hTwo : ∀ᶠ n in atTop, ‖firstReturnPoint x p c q n / x n‖ ≤ 2 :=
    hRel.eventually_le_const (by norm_num)
  have hFreq := matched_actual_bulk_frequency_ratio hm p c q hζ hζsmall τ hcy hBudget hExit
  have hFreqZero := (hFreq.sub_const 1).norm
  have hError : Tendsto (fun n => (8 * Real.pi * a) *
      ‖actualBulkFrequency (originalBulkPoint ζ x p c q τ n) / originalEpsilon0 (x n) - 1‖)
      atTop (𝓝 0) := by
    simpa using hFreqZero.const_mul (8 * Real.pi * a)
  intro ε hε
  filter_upwards [hPhase (ε / 2) (by positivity),
    hError.eventually_lt_const (by positivity : (0 : ℝ) < ε / 2),
    hTwo, hExit, hm.2.2.2.2.2.1.eventually_gt_atTop 0]
    with n hn he ht hex hx
  have hf : ‖firstReturnPoint x p c q n‖ ≤ 2 * ‖x n‖ := by
    rw [norm_div] at ht
    exact (div_le_iff₀ hx).mp ht
  have hb : ‖originalBulkPoint ζ x p c q τ n‖ ≤ 4 * ‖x n‖ := by
    have hh := (exit_norm_bounds hex (le_refl (τ n))).2
    exact hh.trans (by linarith)
  intro k hk
  exact (original_clock_phase_comparison ha hx hb hk).trans_lt
    (by linarith [hn k hk])


/-- One original producer choice, with every old fact retained and Target A actually proved. -/
theorem exists_original_bulk_epsilon_phase_block :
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
          ‖originalBulkSchwarzPhaseError next (originalBulkPoint ζ x p c q τ n) (x n) k‖ < ε) := by
  obtain ⟨ζ, R, a, C, K, B, P, w, x, N₀, p, c, q, τ, next, f,
    hζ, hζsmall, hR, ha, hC, hK, hB, hP, hcompact, hsub, hm, hback,
    hparent, hNorm, hIm, hdefect, hcount, hratio, hQ, hphase, hphaseUniform⟩ :=
      exists_actual_bulk_schwarz_phase_block
  have hcy := hparent.mono (fun _ hn => hn.1)
  have hBudget := hparent.mono (fun _ hn => hn.2.1)
  have hExit := hparent.mono (fun _ hn => hn.2.2.1)
  have hOriginalQ := matched_actual_bulk_Q_ratio hm p c q hζ hζsmall τ hcy hBudget hExit
  have hFrequency := matched_actual_bulk_frequency_ratio hm p c q hζ hζsmall τ hcy hBudget hExit
  have hOriginalPhase := matched_original_bulk_phase_uniform hm p c q hζ hζsmall ha τ next
    hcy hBudget hExit hphaseUniform
  exact ⟨ζ, R, a, C, K, B, P, w, x, N₀, p, c, q, τ, next, f,
    hζ, hζsmall, hR, ha, hC, hK, hB, hP, hcompact, hsub, hm, hback,
    hparent, hNorm, hIm, hdefect, hcount, hratio, hQ, hphase, hphaseUniform,
    hOriginalQ, hFrequency, hOriginalPhase⟩

end WP.Analysis.PainleveOriginalBulkQ
