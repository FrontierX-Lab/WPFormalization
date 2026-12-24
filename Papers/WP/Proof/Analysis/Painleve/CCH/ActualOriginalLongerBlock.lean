import Papers.WP.Proof.Analysis.Painleve.CCH.ActualRestartAdiabaticBlock

/-! Preserve the original actual prefix exactly and append a genuine ordinary-return block. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace WP.Analysis.PainleveLongerBlock
open Complex Set Filter Metric MeasureTheory Finset
open PainleveGlobalSlowFlow PainleveOriginalBulkQ PainleveBulkSchwarzPhase
open PainleveBulkAdiabatic PainleveGlobalPeriods PainleveFiniteBulk PainleveCompactReturn
open PainleveNearZeroReturn PainlevePositivePrefix PainlevePositiveSuffix PainleveCriticalSegment
open PainleveNativeElliptic PainleveNote9FullDomain PainleveNativeActual PainleveNativeEnergy
open PainleveOriginalContour PainleveInitialMatching PainleveBorel
open scoped _root_.Topology NNReal

/-- The old prefix is retained point for point; only its actual endpoint starts the new supplier. -/
def continuedOrbit (oldNext next : ℂ → ℂ) (x : ℂ) (m k : ℕ) : ℂ :=
  if k ≤ m then compactOrbit oldNext x k else
    compactOrbit next (compactOrbit oldNext x m) (k - m)

lemma continuedOrbit_prefix {oldNext next : ℂ → ℂ} {x : ℂ} {m k : ℕ} (hk : k ≤ m) :
    continuedOrbit oldNext next x m k = compactOrbit oldNext x k := ite_eq_left hk

lemma continuedOrbit_suffix (oldNext next : ℂ → ℂ) (x : ℂ) (m j : ℕ) :
    continuedOrbit oldNext next x m (m + j) =
      compactOrbit next (compactOrbit oldNext x m) j := by
  by_cases hj : j = 0
  · subst j
    simp only [Nat.add_zero, continuedOrbit, le_refl, ite_true, compactOrbit_zero]
  · have hh : ¬m + j ≤ m := by omega
    simp only [continuedOrbit, hh, ite_false, Nat.add_sub_cancel_left]

lemma actualCompactStep_mono {C D : ℝ} (hCD : C ≤ D) {x y : ℂ}
    (h : ActualCompactStep C x y) : ActualCompactStep D x y := by
  refine ⟨h.cycle, h.ordinary, h.nontrivial, ?_, ?_, ?_⟩
  · exact h.time.trans (div_le_div_of_nonneg_right hCD (sq_nonneg ‖x‖))
  · exact h.energy.trans (div_le_div_of_nonneg_right hCD (by positivity))
  · exact h.correctedQ.trans (div_le_div_of_nonneg_right hCD (sq_nonneg ‖x‖))

def longerCount (a d ρ : ℝ) : ℕ := macroCount a ρ + macroCount d ρ

/-- Every joined step is still a real actual seven-piece cycle of the same upper solution. -/
theorem continuedOrbit_actual_steps {ζ a d C K B C₂ K₂ B₂ : ℝ}
    {oldNext next : ℂ → ℂ} {x : ℂ} {f g : PrefixSpace}
    (hb : IsActualAdiabaticBlock ζ a C K B oldNext x f)
    (hg : IsActualRestartBlock ζ d C₂ K₂ B₂ next ‖x‖
      (compactOrbit oldNext x (macroCount a ‖x‖)) g) :
    ∀ k < longerCount a d ‖x‖,
      ActualCompactStep (max C C₂)
        (continuedOrbit oldNext next x (macroCount a ‖x‖) k)
        (continuedOrbit oldNext next x (macroCount a ‖x‖) (k + 1)) := by
  intro k hk
  let m := macroCount a ‖x‖
  by_cases hkm : k < m
  · rw [continuedOrbit_prefix (by omega), continuedOrbit_prefix (by omega)]
    exact actualCompactStep_mono (le_max_left _ _) (hb.2.2.2.1 k hkm)
  · have hm : m ≤ k := by omega
    have hj : k - m < macroCount d ‖x‖ := by dsimp [longerCount, m] at hk ⊢; omega
    have heq : k = m + (k - m) := by omega
    rw [heq, show m + (k - m) + 1 = m + ((k - m) + 1) by omega,
      continuedOrbit_suffix, continuedOrbit_suffix]
    exact actualCompactStep_mono (le_max_right _ _) (hg.2.2.1 _ hj)

theorem continuedOrbit_actual_guards {ζ a d C K B C₂ K₂ B₂ : ℝ}
    {oldNext next : ℂ → ℂ} {x : ℂ} {f g : PrefixSpace}
    (hb : IsActualAdiabaticBlock ζ a C K B oldNext x f)
    (hg : IsActualRestartBlock ζ d C₂ K₂ B₂ next ‖x‖
      (compactOrbit oldNext x (macroCount a ‖x‖)) g) :
    ∀ k ≤ longerCount a d ‖x‖,
      OrdinaryUpperEntrance (continuedOrbit oldNext next x (macroCount a ‖x‖) k) ∧
      upperEnergy (continuedOrbit oldNext next x (macroCount a ‖x‖) k) ∈ bulkOuter ζ ∧
      ‖x‖ / 2 ≤ ‖continuedOrbit oldNext next x (macroCount a ‖x‖) k‖ ∧
      ‖continuedOrbit oldNext next x (macroCount a ‖x‖) k‖ ≤ 2 * ‖x‖ ∧
      (continuedOrbit oldNext next x (macroCount a ‖x‖) k).im ≤ -‖x‖ / 32 := by
  intro k hk
  by_cases hkm : k ≤ macroCount a ‖x‖
  · rw [continuedOrbit_prefix hkm]
    have hh := hb.2.2.1 k hkm
    exact ⟨hh.1, hh.2.1, hh.2.2.1, hh.2.2.2.1, by linarith [hh.2.2.2.2, norm_nonneg x]⟩
  · let m := macroCount a ‖x‖
    have hj : k - m ≤ macroCount d ‖x‖ := by dsimp [longerCount, m] at hk ⊢; omega
    rw [show k = m + (k - m) by dsimp [m]; omega, continuedOrbit_suffix]
    exact hg.2.1 _ hj

lemma longerCount_bound {a d ρ : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d) (hρ : 0 ≤ ρ) :
    (longerCount a d ρ : ℝ) ≤ (a + d) * ρ := by
  rw [longerCount, Nat.cast_add]
  have h₁ : (macroCount a ρ : ℝ) ≤ a * ρ := Nat.floor_le (mul_nonneg ha hρ)
  have h₂ : (macroCount d ρ : ℝ) ≤ d * ρ := Nat.floor_le (mul_nonneg hd hρ)
  linarith

theorem continuedOrbit_correctedQ_budget {ζ a d C K B C₂ K₂ B₂ : ℝ}
    (ha : 0 < a) (hd : 0 < d) (hC : 0 < C) (_hC₂ : 0 < C₂)
    {oldNext next : ℂ → ℂ} {x : ℂ} (hx : 0 < ‖x‖) {f g : PrefixSpace}
    (hb : IsActualAdiabaticBlock ζ a C K B oldNext x f)
    (hg : IsActualRestartBlock ζ d C₂ K₂ B₂ next ‖x‖
      (compactOrbit oldNext x (macroCount a ‖x‖)) g) :
    ∀ k ≤ longerCount a d ‖x‖,
      ‖correctedCompactQ (continuedOrbit oldNext next x (macroCount a ‖x‖)) k -
        correctedCompactQ (continuedOrbit oldNext next x (macroCount a ‖x‖)) 0‖ ≤
          4 * (a + d) * max C C₂ / ‖x‖ := by
  intro k hk
  apply finite_correctedQ_scaled_budget (le_max_left C C₂ |>.trans' hC.le) hx
  · exact (Nat.cast_le.mpr hk).trans (longerCount_bound ha.le hd.le (norm_nonneg x))
  · intro j hj
    exact continuedOrbit_actual_steps hb hg j (hj.trans_le hk)
  · intro j hj
    exact (continuedOrbit_actual_guards hb hg j (hj.le.trans hk)).2.2.1

lemma longerCount_family_ratio {a d : ℝ} (ha : 0 < a) (hd : 0 < d)
    (b : ℕ → ℂ) (hNorm : Tendsto (fun n => ‖b n‖) atTop atTop) :
    Tendsto (fun n => (longerCount a d ‖b n‖ : ℝ) / ‖b n‖) atTop (𝓝 (a + d)) := by
  have hh := (macro_count_family_limits ha b hNorm).2.add
    (macro_count_family_limits hd b hNorm).2
  simpa only [longerCount, Nat.cast_add, add_div] using hh


/-- Explicit whole actual paths: every piece is the same original holomorphic solution. -/
theorem continuedOrbit_holomorphic_paths {ζ a d C K B C₂ K₂ B₂ : ℝ}
    {oldNext next : ℂ → ℂ} {x : ℂ} {f g : PrefixSpace}
    (hb : IsActualAdiabaticBlock ζ a C K B oldNext x f)
    (hg : IsActualRestartBlock ζ d C₂ K₂ B₂ next ‖x‖
      (compactOrbit oldNext x (macroCount a ‖x‖)) g)
    {k : ℕ} (hk : k < longerCount a d ‖x‖) :
    let X := continuedOrbit oldNext next x (macroCount a ‖x‖)
    ∃ A M : ℝ, ∃ F : Fin 7 → PrefixSpace, 0 < A ∧ 0 < M ∧
      IsActualCompactCycle A M (upperEnergy (X k)) (X k) F ∧
      X (k + 1) = prefixCurveX (X k) (F 6) 1 ∧
      prefixCurveX (X k) (F 0) 0 = X k ∧
      (∀ i : Fin 6,
        prefixCurveX (X k) (F i.castSucc) 1 = prefixCurveX (X k) (F i.succ) 0 ∧
        prefixCurveS (upperEnergy (X k)) (X k) (F i.castSucc) 1 =
          prefixCurveS (upperEnergy (X k)) (X k) (F i.succ) 0 ∧
        compactCurveV i.castSucc (upperEnergy (X k)) (X k) (F i.castSucc) 1 =
          compactCurveV i.succ (upperEnergy (X k)) (X k) (F i.succ) 0) ∧
      ∀ i : Fin 7, ∀ t ∈ Icc (0 : ℝ) 1,
        AnalyticAt ℂ (actualNativeSolution .upper) (prefixCurveX (X k) (F i) t) ∧
        actualNativeSolution .upper (prefixCurveX (X k) (F i) t) = positivePieceCoordinate i t ∧
        deriv (actualNativeSolution .upper) (prefixCurveX (X k) (F i) t) =
          compactCurveV i (upperEnergy (X k)) (X k) (F i) t ∧
        actualNativeEnergy .upper (prefixCurveX (X k) (F i) t) =
          prefixCurveS (upperEnergy (X k)) (X k) (F i) t := by
  obtain ⟨A, M, F, hA, hM, hc, he⟩ := (continuedOrbit_actual_steps hb hg k hk).cycle
  refine ⟨A, M, F, hA, hM, hc, he, (compact_cycle_base hc).1,
    compact_cycle_join hc, ?_⟩
  intro i t ht
  have hh := (hc.2.2 i).2.2.2.2 t ht
  exact ⟨hh.1, hh.2.1, hh.2.2.1, hh.2.2.2.1⟩

lemma scaled_restart_position {ρ : ℝ} (hρ : 0 < ρ) {y : ℂ}
    (hlo : 3 * ρ / 4 ≤ ‖y‖) (hhi : ‖y‖ ≤ 5 * ρ / 4) (him : y.im ≤ -ρ / 16) :
    3 / 4 ≤ ‖y / (ρ : ℂ)‖ ∧ ‖y / (ρ : ℂ)‖ ≤ 5 / 4 ∧
      (y / (ρ : ℂ)).im ≤ -1 / 16 := by
  rw [norm_div, norm_real, Real.norm_eq_abs, abs_of_pos hρ, Complex.div_ofReal_im]
  exact ⟨(le_div_iff₀ hρ).mpr (by linarith),
    (div_le_iff₀ hρ).mpr (by linarith), (div_le_iff₀ hρ).mpr (by linarith)⟩

theorem actual_restart_inverse_shadow {ζ d C K B ρ : ℝ} (hζ : 0 < ζ)
    (hζsmall : ζ ≤ 1 / 16) (hd : 0 < d) (hρ : 0 < ρ) {next : ℂ → ℂ} {y : ℂ}
    (hlo : 3 * ρ / 4 ≤ ‖y‖) (hhi : ‖y‖ ≤ 5 * ρ / 4) (him : y.im ≤ -ρ / 16)
    (hs : upperEnergy y ∈ restartInner ζ) {g : PrefixSpace}
    (hg : IsActualRestartBlock ζ d C K B next ρ y g) {j : ℕ} (hj : j ≤ macroCount d ρ) :
    ‖compactScaledState ρ (compactOrbit next y j) -
      inverseSlowState (upperEnergy y) (y / (ρ : ℂ)) ((j : ℝ) / ρ)‖ ≤ K / ρ := by
  have hz := scaled_restart_position hρ hlo hhi him
  have ht : (j : ℝ) / ρ ∈ Icc (0 : ℝ) d := by
    refine ⟨div_nonneg (Nat.cast_nonneg j) hρ.le, (div_le_iff₀ hρ).mpr ?_⟩
    exact (Nat.cast_le.mpr hj).trans (Nat.floor_le (mul_nonneg hd.le hρ.le))
  rw [(restart_slow_equals_inverse hζ hζsmall hd hs hz.1 hz.2.1 hg.1 ht).2]
  exact hg.2.2.2.1 j hj

/-- Both continuous and discrete restart guards are proved from the actual endpoint geometry. -/
theorem actual_restart_inverse_guard {ζ d C K B ρ : ℝ} (hζ : 0 < ζ)
    (hζsmall : ζ ≤ 1 / 16) (hd : 0 < d) (hρ : 0 < ρ) {next : ℂ → ℂ} {y : ℂ}
    (hlo : 3 * ρ / 4 ≤ ‖y‖) (hhi : ‖y‖ ≤ 5 * ρ / 4) (him : y.im ≤ -ρ / 16)
    (hs : upperEnergy y ∈ restartInner ζ) {g : PrefixSpace}
    (hg : IsActualRestartBlock ζ d C K B next ρ y g) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) d) :
    affineSchwarzClock (upperEnergy y) (y / (ρ : ℂ)) t ∈ schwarzImage ∧
      inverseSlowS (upperEnergy y) (y / (ρ : ℂ)) t ∈ note9FullDomain ∧
      1 / 2 ≤ ‖inverseSlowZ (upperEnergy y) (y / (ρ : ℂ)) t‖ ∧
      (inverseSlowZ (upperEnergy y) (y / (ρ : ℂ)) t).im ≤ -1 / 32 := by
  have hz := scaled_restart_position hρ hlo hhi him
  have heq := restart_slow_equals_inverse hζ hζsmall hd hs hz.1 hz.2.1 hg.1 ht
  have hdom := restart_unit_actual_domain hζ hζsmall hs hz.1 hz.2.1 hg.1 (t / d)
  refine ⟨heq.1, ?_, ?_, ?_⟩
  · change inverseSlowState (upperEnergy y) (y / (ρ : ℂ)) t 0 ∈ _
    rw [heq.2]
    exact hdom.1
  · change 1 / 2 ≤ ‖inverseSlowState (upperEnergy y) (y / (ρ : ℂ)) t 1‖
    rw [heq.2]
    exact hdom.2
  · change (inverseSlowState (upperEnergy y) (y / (ρ : ℂ)) t 1).im ≤ _
    rw [heq.2]
    have hv : ‖g (prefixProjection (t / d))‖ ≤ restartRadius ζ := by
      simpa only [slowPath, add_sub_cancel_left] using unit_slow_tube hg.1 (t / d)
    have hI := (abs_le.mp ((Complex.abs_im_le_norm _).trans
      ((norm_le_pi_norm (g (prefixProjection (t / d))) 1).trans hv))).2
    change ((y / (ρ : ℂ))  + g (prefixProjection (t / d)) 1).im ≤ _
    simp only [Complex.add_im]
    have hr : restartRadius ζ ≤ 1 / 64 := min_le_right _ _
    linarith [hz.2.2]


/-- The same original producer now has genuinely more actual ordinary returns.
The old certified prefix is unchanged and the new suffix uses its exact actual endpoint. -/
theorem exists_actual_longer_original_block :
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
      (∃ (d C₂ K₂ B₂ : ℝ) (next₂ : ℂ → ℂ) (g : ℕ → PrefixSpace),
        0 < d ∧ 0 < C₂ ∧ 0 < K₂ ∧ 0 < B₂ ∧
        let b := originalBulkPoint ζ x p c q τ
        let m := fun n => macroCount a ‖b n‖
        let y := fun n => compactOrbit next (b n) (m n)
        let U := fun n => continuedOrbit next next₂ (b n) (m n)
        (∀ᶠ n : ℕ in atTop,
          IsActualRestartBlock ζ d C₂ K₂ B₂ next₂ ‖b n‖ (y n) (g n) ∧
          (∀ k ≤ m n, U n k = compactOrbit next (b n) k) ∧
          (∀ k < longerCount a d ‖b n‖, ActualCompactStep (max C C₂) (U n k) (U n (k + 1))) ∧
          (∀ k ≤ longerCount a d ‖b n‖,
            OrdinaryUpperEntrance (U n k) ∧ upperEnergy (U n k) ∈ bulkOuter ζ ∧
            ‖b n‖ / 2 ≤ ‖U n k‖ ∧ ‖U n k‖ ≤ 2 * ‖b n‖ ∧ (U n k).im ≤ -‖b n‖ / 32) ∧
          (∀ j ≤ macroCount d ‖b n‖,
            ‖compactScaledState ‖b n‖ (U n (m n + j)) -
              inverseSlowState (upperEnergy (y n)) (y n / (‖b n‖ : ℂ))
                ((j : ℝ) / ‖b n‖)‖ ≤ K₂ / ‖b n‖) ∧
          (∀ t ∈ Icc (0 : ℝ) d,
            affineSchwarzClock (upperEnergy (y n)) (y n / (‖b n‖ : ℂ)) t ∈ schwarzImage ∧
            inverseSlowS (upperEnergy (y n)) (y n / (‖b n‖ : ℂ)) t ∈ note9FullDomain ∧
            1 / 2 ≤ ‖inverseSlowZ (upperEnergy (y n)) (y n / (‖b n‖ : ℂ)) t‖ ∧
            (inverseSlowZ (upperEnergy (y n)) (y n / (‖b n‖ : ℂ)) t).im ≤ -1 / 32) ∧
          (∀ k ≤ longerCount a d ‖b n‖,
            ‖correctedCompactQ (U n) k - correctedCompactQ (U n) 0‖ ≤
              4 * (a + d) * max C C₂ / ‖b n‖)) ∧
        Tendsto (fun n => macroCount d ‖b n‖) atTop atTop ∧
        Tendsto (fun n => (longerCount a d ‖b n‖ : ℝ) / ‖b n‖) atTop (𝓝 (a + d))) := by
  classical
  obtain ⟨ζ, R, a, C, K, B, P, w, x, N₀, p, c, q, τ, next, f,
    hζ, hζsmall, hR, ha, hC, hK, hB, hP, hcompact, hsub, hm, hback,
    hparent, hNorm, hIm, hdefect, hcount, hratio, hQ, hphase, hphaseUniform,
    hOriginalQ, hFrequency, hOriginalPhase⟩ := exists_original_bulk_epsilon_phase_block
  obtain ⟨d, C₂, K₂, B₂, T, next₂, hd, hC₂, hK₂, hB₂, _hT, hblocks⟩ :=
    exists_actual_restart_block_constants hζ hζsmall
  let b := originalBulkPoint ζ x p c q τ
  let m := fun n => macroCount a ‖b n‖
  let y := fun n => compactOrbit next (b n) (m n)
  let valid := fun n : ℕ => T ≤ ‖b n‖ ∧ upperEnergy (y n) ∈ restartInner ζ ∧
    3 * ‖b n‖ / 4 ≤ ‖y n‖ ∧ ‖y n‖ ≤ 5 * ‖b n‖ / 4 ∧
    (y n).im ≤ -‖b n‖ / 16 ∧ OrdinaryUpperEntrance (y n)
  let g := fun n : ℕ => if h : valid n then
    Classical.choose (hblocks ‖b n‖ (y n) h.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1
      h.2.1 h.2.2.2.2.2) else 0
  have hError : Tendsto (fun n => K / ‖b n‖) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero, Function.comp_def] using
      (tendsto_const_nhds (x := K)).mul (tendsto_inv_atTop_zero.comp hNorm)
  have hv : ∀ᶠ n in atTop, valid n := by
    filter_upwards [hparent, hNorm.eventually_ge_atTop T, hNorm.eventually_gt_atTop 0,
      hError.eventually_le_const (restartRadius_pos hζ)] with n hn ht hp he
    have hx := bulk_exit_ordinary_start hn.2.2.1
    have hh := actual_old_endpoint_restart hζ hp hx.2.2.1 hx.2.2.2 hn.2.2.2.2 he
      (le_refl (m n))
    exact ⟨ht, hh⟩
  have hg : ∀ᶠ n in atTop, IsActualRestartBlock ζ d C₂ K₂ B₂ next₂ ‖b n‖ (y n) (g n) := by
    filter_upwards [hv] with n hn
    simpa only [g, dite_eq_left hn] using
      Classical.choose_spec (hblocks ‖b n‖ (y n) hn.1 hn.2.2.1 hn.2.2.2.1 hn.2.2.2.2.1
        hn.2.1 hn.2.2.2.2.2)
  refine ⟨ζ, R, a, C, K, B, P, w, x, N₀, p, c, q, τ, next, f,
    hζ, hζsmall, hR, ha, hC, hK, hB, hP, hcompact, hsub, hm, hback,
    hparent, hNorm, hIm, hdefect, hcount, hratio, hQ, hphase, hphaseUniform,
    hOriginalQ, hFrequency, hOriginalPhase, d, C₂, K₂, B₂, next₂, g, hd, hC₂, hK₂, hB₂,
    ?_, (macro_count_family_limits hd b hNorm).1, longerCount_family_ratio ha hd b hNorm⟩
  filter_upwards [hparent, hv, hg, hNorm.eventually_gt_atTop 0] with n hn hvn hgn hp
  have hb := hn.2.2.2.2
  refine ⟨hgn, (fun _ hk => continuedOrbit_prefix hk), continuedOrbit_actual_steps hb hgn,
    continuedOrbit_actual_guards hb hgn, ?_, ?_,
    continuedOrbit_correctedQ_budget ha hd hC hC₂ hp hb hgn⟩
  · intro j hj
    rw [continuedOrbit_suffix]
    exact actual_restart_inverse_shadow hζ hζsmall hd hp hvn.2.2.1 hvn.2.2.2.1
      hvn.2.2.2.2.1 hvn.2.1 hgn hj
  · intro t ht
    exact actual_restart_inverse_guard hζ hζsmall hd hp hvn.2.2.1 hvn.2.2.2.1
      hvn.2.2.2.2.1 hvn.2.1 hgn ht

end WP.Analysis.PainleveLongerBlock
