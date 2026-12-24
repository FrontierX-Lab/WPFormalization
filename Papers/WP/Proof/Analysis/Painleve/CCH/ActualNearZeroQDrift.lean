import Papers.WP.Proof.Analysis.Painleve.CCH.ActualBulkSchwarzPhaseBlock

/-! True first-return Q calibration and actual near-zero step data for original normalization A. -/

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

/-- The complex period product, never its modulus or a fictitious exact discrete invariant. -/
def actualQ (x : ℂ) : ℂ := x * globalOriginalJ (upperEnergy x)

lemma ActualBulkStep.norm_start {x y : ℂ} (h : ActualBulkStep x y) : 1 ≤ ‖x‖ := by
  obtain ⟨hs, _q, _hq, _hy⟩ := h.positive_lift
  exact hs.2.2.2.1

/-- This is the proved true reciprocal-period remainder of the SAME actual positive lift. -/
lemma ActualBulkStep.time_leading_error {x y : ℂ} (h : ActualBulkStep x y) :
    ‖y - x - positiveNote9ReciprocalPeriod (upperEnergy x)‖ ≤
      2000000000000 / (‖x‖ * ‖upperEnergy x‖) := by
  obtain ⟨hs, q, _hq, rfl⟩ := h.positive_lift
  have hL : positivePartialL 6 (upperEnergy x) 1 =
      positiveNote9ReciprocalPeriod (upperEnergy x) := by
    simpa only [positivePartialL, Bool.true_eq, ite_true, positiveNote9ReciprocalPeriod_eq] using
      positiveLongPartial_end true (upperEnergy x)
  simpa only [hL] using q.time_90 6 ⟨1, by norm_num⟩

lemma ActualBulkStep.time_log_radius {x y : ℂ} (h : ActualBulkStep x y) :
    ‖y - x‖ ≤ 51200 * nearZeroLog ‖x‖ := by
  obtain ⟨hs, _q, _hq, _hy⟩ := h.positive_lift
  exact h.time_bound.trans (mul_le_mul_of_nonneg_left (nearZero_log_comparison hs) (by norm_num))

lemma ActualBulkStep.energy_increment_norm {x y : ℂ} (h : ActualBulkStep x y) :
    ‖upperEnergy y - upperEnergy x‖ ≤ 40 / ‖x‖ := by
  have hi : 0 ≤ (upperEnergy y - upperEnergy x).im :=
    (by positivity : (0 : ℝ) ≤ 2 / ‖x‖).trans h.energy_lower
  have hc : |(upperEnergy y - upperEnergy x).re| ≤ (upperEnergy y - upperEnergy x).im := by
    linarith [h.energy_cone]
  have hu : (upperEnergy y - upperEnergy x).im ≤ 20 / ‖x‖ := h.energy_upper
  exact (complex_cone_norm hc).trans
    ((mul_le_mul_of_nonneg_left hu (by norm_num : (0 : ℝ) ≤ 2)).trans_eq (by ring))

/-- The sealed original first return has the actual Jg zero-endpoint calibration. -/
lemma matched_first_period_limit {w x : ℕ → ℂ} {N₀ : ℕ}
    (hm : HasOriginalMatchingData w x N₀)
    (p : ℕ → Fin 3 → PrefixSpace) (c : ℕ → PrefixSpace) (q : ℕ → Fin 3 → PrefixSpace)
    (hcy : ∀ᶠ n : ℕ in atTop,
      IsActualSevenPieceCycle (x n) (upperEnergy (x n)) (p n) (c n) (q n)) :
    Tendsto (fun n => globalOriginalJ (upperEnergy (firstReturnPoint x p c q n)))
      atTop (𝓝 (-24 / 5 : ℂ)) := by
  have hflux := actual_seven_cycle_leading_flux hm p c q hcy
  obtain ⟨hXScale, hSScale, hXS⟩ := matched_first_return_scaled_limits hm p c q hcy hflux
  obtain ⟨_hn, hsZero, hdom⟩ := nearZeroInitial_of_scaled_limits windowScale
    (firstReturnPoint x p c q) (fun n => upperEnergy (firstReturnPoint x p c q n))
    secondEntranceEnergyCoefficient secondEntranceEnergyCoefficient_coordinates.2.2.1
    (lt_trans (by norm_num : (1 : ℝ) < 10) secondEntranceEnergyCoefficient_coordinates.2.2.2)
    windowScale_tendsto hXScale hSScale hXS nearZeroRadius_pos
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨η, hη, hJ⟩ := exists_bulk_period_accuracy (ε / 2) (by positivity)
  filter_upwards [hdom, hsZero.norm.eventually_lt_const (by simpa using hη)] with n hd hn
  rw [dist_eq_norm, (globalOriginal_pair_eq_local hd.fullDomain).1]
  exact (hJ _ hd.parameter.1 hn.le).trans_lt (by linarith)

/-- The SAME original x,n and SAME first-return witnesses, with complex phase retained. -/
lemma matched_first_Q_ratio {w x : ℕ → ℂ} {N₀ : ℕ}
    (hm : HasOriginalMatchingData w x N₀)
    (p : ℕ → Fin 3 → PrefixSpace) (c : ℕ → PrefixSpace) (q : ℕ → Fin 3 → PrefixSpace)
    (hcy : ∀ᶠ n : ℕ in atTop,
      IsActualSevenPieceCycle (x n) (upperEnergy (x n)) (p n) (c n) (q n)) :
    Tendsto (fun n => actualQ (firstReturnPoint x p c q n) / x n)
      atTop (𝓝 (-24 / 5 : ℂ)) := by
  have hh := (matched_first_return_relative hm p c q hcy).mul
    (matched_first_period_limit hm p c q hcy)
  simpa only [actualQ, one_mul, div_mul_eq_mul_div] using hh



/-- Exact product expansion exposing the cancellation J*L − J*L, not discrete conservation. -/
lemma Q_increment_identity (x y J Jnew L ds : ℂ) (hx : x ≠ 0) :
    y * Jnew - x * J = (y - x - L) * J +
      x * (Jnew - J - L * ds / 2) + (y - x) * (Jnew - J) +
        x * (ds + 2 * J / x) * L / 2 := by
  field_simp [hx]
  ring

/-- Actual first-order period remainder, obtained from the proved analytic compact tube. -/
lemma period_first_remainder {s z : ℂ} {H Ct : ℝ} (hH : 0 ≤ H) (hCt : 0 ≤ Ct)
    (hJ : ‖positiveNote9Period s‖ ≤ H) (hr : ‖nativeRho s‖ ≤ H)
    (hd : ‖z - s‖ ≤ 1)
    (ht : ‖positiveNote9Period z - positiveNote9Period s -
      (positiveNote9ReciprocalPeriod s / 2) * (z - s) +
        nativeRho s * positiveNote9Period s * (z - s) ^ 2 / 8‖ ≤ Ct * ‖z - s‖ ^ 3) :
    ‖positiveNote9Period z - positiveNote9Period s -
      positiveNote9ReciprocalPeriod s * (z - s) / 2‖ ≤ (Ct + H ^ 2) * ‖z - s‖ ^ 2 := by
  let A := positiveNote9Period z - positiveNote9Period s -
    positiveNote9ReciprocalPeriod s * (z - s) / 2
  let B := nativeRho s * positiveNote9Period s * (z - s) ^ 2 / 8
  have ht' : ‖A + B‖ ≤ Ct * ‖z - s‖ ^ 3 := by simpa only [A, B, div_mul_eq_mul_div] using ht
  have hb : ‖B‖ ≤ H ^ 2 * ‖z - s‖ ^ 2 / 8 := by
    simp only [B, norm_div, norm_mul, norm_pow, Complex.norm_ofNat]
    have hp := mul_le_mul hr hJ (norm_nonneg _) hH
    simpa only [pow_two] using div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hp (sq_nonneg ‖z - s‖)) (by norm_num : (0 : ℝ) ≤ 8)
  have ha := (norm_sub_le (A + B) B).trans (add_le_add ht' hb)
  rw [add_sub_cancel_right] at ha
  have hp : ‖z - s‖ ^ 3 ≤ ‖z - s‖ ^ 2 := by
    rw [pow_succ]
    exact mul_le_of_le_one_right (sq_nonneg _) hd
  change ‖A‖ ≤ _
  nlinarith [mul_le_mul_of_nonneg_left hp hCt, sq_nonneg H, sq_nonneg ‖z - s‖]

/-- Every actual near-zero return starting in a fixed compact away from zero has o(1) Q drift.
This is a genuine derived estimate of the positive lift; no Q matching premise is supplied. -/
theorem exists_actual_Q_drift_on_compact (K : Set ℂ) (hK : IsCompact K)
    (hsub : K ⊆ compactReturnDomain) (η : ℝ) (hη : 0 < η)
    (hsep : ∀ s ∈ K, η ≤ ‖s‖) :
    ∃ C R : ℝ, 0 < C ∧ 0 < R ∧ ∀ x y : ℂ,
      ActualBulkStep x y → upperEnergy x ∈ K → R ≤ ‖x‖ →
        ‖actualQ y - actualQ x‖ ≤ C * nearZeroLog ‖x‖ / ‖x‖ := by
  obtain ⟨ε, H, Ct, _Cg, hε, hH, hCt, _hCg, hstatic, hlocal⟩ :=
    exists_compact_analytic_bounds K hK hsub
  let D := Ct + H ^ 2
  let A := 2000000000000 / η
  let B := 20 * H + 1600 * D
  let C := A * H + 1600 * D + 51200 * B + nearZeroEnergyConstant * H + 1
  let R := max 40 (40 / ε)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hE : 0 ≤ nearZeroEnergyConstant := by norm_num [nearZeroEnergyConstant]
  refine ⟨C, R, by dsimp [C]; positivity,
    lt_of_lt_of_le (by norm_num : (0 : ℝ) < 40) (le_max_left _ _), ?_⟩
  intro x y hstep hs hR
  let r := ‖x‖
  let d := upperEnergy y - upperEnergy x
  let J := positiveNote9Period (upperEnergy x)
  let Jnew := positiveNote9Period (upperEnergy y)
  let L := positiveNote9ReciprocalPeriod (upperEnergy x)
  have hr40 : 40 ≤ r := (le_max_left _ _).trans hR
  have hr : 0 < r := by linarith
  have hr1 : 1 ≤ r := by linarith
  have hx : x ≠ 0 := norm_pos_iff.mp hr
  have hlog : 1 ≤ nearZeroLog r := nearZeroLog_ge_one hr1
  have hJn : ‖J‖ ≤ H := by
    simpa only [J, compactStaticData, Matrix.cons_val_zero] using hstatic _ hs 0
  have hLn : ‖L‖ ≤ H := by simpa [L, compactStaticData] using hstatic _ hs 1
  have hRn : ‖nativeRho (upperEnergy x)‖ ≤ H := by
    simpa [compactStaticData] using hstatic _ hs 2
  have hd : ‖d‖ ≤ 40 / r := ActualBulkStep.energy_increment_norm hstep
  have hdε : ‖d‖ ≤ ε := hd.trans ((div_le_iff₀ hr).mpr (by
    have hh := (div_le_iff₀ hε).mp ((le_max_right _ _).trans hR)
    nlinarith))
  have hd1 : ‖d‖ ≤ 1 := hd.trans ((div_le_one hr).mpr hr40)
  have hl := hlocal (upperEnergy x) hs (upperEnergy y) hdε
  have ht : ‖Jnew - J - L * d / 2‖ ≤ D * ‖d‖ ^ 2 :=
    period_first_remainder hH.le hCt hJn hRn hd1 hl.2.1
  have htR : ‖Jnew - J - L * d / 2‖ ≤ 1600 * D / r ^ 2 := by
    apply ht.trans
    calc
      _ ≤ D * (40 / r) ^ 2 := by gcongr
      _ = _ := by ring
  have htR1 : 1600 * D / r ^ 2 ≤ 1600 * D / r :=
    div_le_div_of_nonneg_left (by positivity) hr (by nlinarith)
  have hdiff : ‖Jnew - J‖ ≤ B / r := by
    have hh := norm_sub_le (Jnew - J - L * d / 2) (-L * d / 2)
    have he : Jnew - J - L * d / 2 - -L * d / 2 = Jnew - J := by ring
    rw [he] at hh
    have hp : ‖-L * d / 2‖ ≤ 20 * H / r := by
      simp only [norm_div, norm_mul, norm_neg, Complex.norm_ofNat]
      calc
        _ ≤ H * (40 / r) / 2 := by gcongr
        _ = _ := by ring
    calc
      _ ≤ 1600 * D / r ^ 2 + 20 * H / r := hh.trans (add_le_add htR hp)
      _ ≤ 1600 * D / r + 20 * H / r := by linarith [htR1]
      _ = B / r := by dsimp [B]; ring
  have htime : ‖y - x - L‖ ≤ A / r := by
    apply (ActualBulkStep.time_leading_error hstep).trans
    calc
      _ ≤ 2000000000000 / (r * η) := by gcongr; exact hsep _ hs
      _ = _ := by dsimp [A]; ring
  have hdelta : ‖y - x‖ ≤ 51200 * nearZeroLog r := ActualBulkStep.time_log_radius hstep
  have henergy : ‖d + 2 * J / x‖ ≤ nearZeroEnergyConstant * nearZeroLog r / r ^ 2 :=
    hstep.centered_error_bound
  have hQ : actualQ y - actualQ x = y * Jnew - x * J := by
    have hxD := compactReturnDomain_subset (hsub hs)
    have hyD : upperEnergy y ∈ note9FullDomain := hl.1 (by
      rw [mem_closedBall, dist_eq_norm])
    rw [actualQ, actualQ, (globalOriginal_pair_eq_local hyD).1,
      (globalOriginal_pair_eq_local hxD).1]
  rw [hQ, Q_increment_identity x y J Jnew L d hx]
  apply norm_add₄_le.trans
  simp only [norm_mul, norm_div, Complex.norm_ofNat]
  calc
    _ ≤ (A / r) * H + r * (1600 * D / r ^ 2) +
        (51200 * nearZeroLog r) * (B / r) +
        r * (nearZeroEnergyConstant * nearZeroLog r / r ^ 2) * H / 2 := by gcongr
    _ = (A * H + 1600 * D) / r +
        (51200 * B + nearZeroEnergyConstant * H / 2) * nearZeroLog r / r := by
      field_simp
      ring
    _ ≤ C * nearZeroLog r / r := by
      have hh := mul_le_mul_of_nonneg_left hlog (show 0 ≤ A * H + 1600 * D by positivity)
      rw [← add_div]
      apply (div_le_div_iff_of_pos_right hr).mpr
      dsimp [C]
      nlinarith [mul_nonneg (mul_nonneg hE hH.le)
        (le_trans (by norm_num : (0 : ℝ) ≤ 1) hlog)]

end WP.Analysis.PainleveOriginalBulkQ
