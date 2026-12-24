import Papers.WP.Proof.Analysis.Painleve.CCH.ActualAngularPrefixCompatibility

/-! One original tuple retains its entire certified prefix under the true Angular selector. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace WP.Analysis.PainleveOriginalClockBridge
open Complex Set Filter Metric MeasureTheory
open PainleveOriginalBulkQ PainleveBulkSchwarzPhase PainleveClockBootstrap PainleveAngularReturn
open PainleveBulkAdiabatic PainleveFiniteBulk PainleveCompactReturn PainlevePositivePrefix
open PainlevePositiveSuffix PainleveCriticalSegment PainleveNativeElliptic PainleveNote9FullDomain
open PainleveOriginalSchwarz PainleveInitialMatching PainleveNativeEnergy PainleveNativeActual
open PainleveOriginalContour PainleveEntranceEnergy PainleveEntranceSequence PainleveLogEntrance
open PainleveNearZeroReturn
open scoped _root_.Topology

/-- Two certified real return chains from the same initial point have the same prefix. -/
lemma actual_return_chains_same_prefix {C D : ℝ} (X Y : ℕ → ℂ) {m : ℕ}
    (h₀ : X 0 = Y 0) (hX : ∀ k < m, ActualCompactStep C (X k) (X (k + 1)))
    (hY : ∀ k < m, ActualCompactStep D (Y k) (Y (k + 1))) : ∀ k ≤ m, X k = Y k := by
  intro k
  induction k with
  | zero => intro _; exact h₀
  | succ k ih =>
    intro hk
    have hs := hX k (by omega)
    rw [ih (by omega)] at hs
    exact actual_compact_step_endpoint_unique hs (hY k (by omega))

/-- A longer true bootstrap chain agrees on the old prefix regardless of supplier choices. -/
theorem actual_bootstrap_old_prefix_compatibility {ζ a T C K B D : ℝ} (haT : a ≤ T)
    {oldNext next : ℂ → ℂ} {x : ℂ} {f : PrefixSpace}
    (hb : IsActualAdiabaticBlock ζ a C K B oldNext x f)
    (hNew : ∀ k < macroCount T ‖x‖,
      ActualCompactStep D (compactOrbit next x k) (compactOrbit next x (k + 1))) :
    ∀ k ≤ macroCount a ‖x‖, compactOrbit next x k = compactOrbit oldNext x k := by
  apply actual_return_chains_same_prefix (compactOrbit next x) (compactOrbit oldNext x)
    (m := macroCount a ‖x‖) rfl
  · intro k hk
    exact hNew k (hk.trans_le
      (Nat.floor_mono (mul_le_mul_of_nonneg_right haT (norm_nonneg x))))
  · exact hb.2.2.2.1

/-- The same old producer is consumed once; no new actual path or phase is assumed. -/
theorem exists_original_compatible_angular_prefix :
    ∃ (ζ R a C K B P N C₂ : ℝ) (w x : ℕ → ℂ) (N₀ : ℕ)
      (p : ℕ → Fin 3 → PrefixSpace) (c : ℕ → PrefixSpace)
      (q : ℕ → Fin 3 → PrefixSpace) (τ : ℕ → ℕ) (oldNext next : ℂ → ℂ) (f : ℕ → PrefixSpace),
      0 < ζ ∧ ζ ≤ 1 / 16 ∧ 0 < R ∧ 0 < a ∧ 0 < C ∧ 0 < K ∧ 0 < B ∧ 0 < P ∧ 2 ≤ N ∧ 0 < C₂ ∧
      IsCompact (fixedBulkCompact ζ) ∧ fixedBulkCompact ζ ⊆ compactReturnDomain ∧
      HasOriginalMatchingData w x N₀ ∧
      (∀ n : ℕ, ¬BulkInitialBudget ζ R (firstReturnPoint x p c q n) → τ n = 0) ∧
      (∀ᶠ n : ℕ in atTop,
        IsActualSevenPieceCycle (x n) (upperEnergy (x n)) (p n) (c n) (q n) ∧
        BulkInitialBudget ζ R (firstReturnPoint x p c q n) ∧
        IsActualFiniteBulkExit ζ (firstReturnPoint x p c q n) (τ n) ∧ 2 ≤ 1 + τ n ∧
        IsActualAdiabaticBlock ζ a C K B oldNext (originalBulkPoint ζ x p c q τ n) (f n)) ∧
      Tendsto (fun n => ‖originalBulkPoint ζ x p c q τ n‖) atTop atTop ∧
      Tendsto (fun n => (originalBulkPoint ζ x p c q τ n).im) atTop atBot ∧
      Tendsto (fun n => bulkCenteredEnergyDefect ζ (firstReturnPoint x p c q n) (τ n))
        atTop (𝓝 0) ∧
      Tendsto (fun n => macroCount a ‖originalBulkPoint ζ x p c q τ n‖) atTop atTop ∧
      Tendsto (fun n => (macroCount a ‖originalBulkPoint ζ x p c q τ n‖ : ℝ) /
        ‖originalBulkPoint ζ x p c q τ n‖) atTop (𝓝 a) ∧
      Tendsto (fun n => correctedCompactQ (compactOrbit oldNext (originalBulkPoint ζ x p c q τ n))
        (macroCount a ‖originalBulkPoint ζ x p c q τ n‖) -
          correctedCompactQ (compactOrbit oldNext (originalBulkPoint ζ x p c q τ n)) 0)
        atTop (𝓝 0) ∧
      (∀ᶠ n : ℕ in atTop, ∀ k ≤ macroCount a ‖originalBulkPoint ζ x p c q τ n‖,
        ‖actualBulkSchwarzPhaseError oldNext (originalBulkPoint ζ x p c q τ n) k‖ ≤
          P / ‖originalBulkPoint ζ x p c q τ n‖) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
        ∀ k ≤ macroCount a ‖originalBulkPoint ζ x p c q τ n‖,
          ‖actualBulkSchwarzPhaseError oldNext (originalBulkPoint ζ x p c q τ n) k‖ < ε) ∧
      Tendsto (fun n => actualQ (originalBulkPoint ζ x p c q τ n) / x n)
        atTop (𝓝 (-24 / 5 : ℂ)) ∧
      Tendsto (fun n => actualBulkFrequency (originalBulkPoint ζ x p c q τ n) /
        originalEpsilon0 (x n)) atTop (𝓝 1) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
        ∀ k ≤ macroCount a ‖originalBulkPoint ζ x p c q τ n‖,
          ‖originalBulkSchwarzPhaseError oldNext (originalBulkPoint ζ x p c q τ n) (x n) k‖ < ε) ∧
      (∀ᶠ n : ℕ in atTop, N ≤ ‖originalBulkPoint ζ x p c q τ n‖ ∧
        (∀ k < macroCount a ‖originalBulkPoint ζ x p c q τ n‖,
          next (compactOrbit oldNext (originalBulkPoint ζ x p c q τ n) k) =
            oldNext (compactOrbit oldNext (originalBulkPoint ζ x p c q τ n) k)) ∧
        (∀ k ≤ macroCount a ‖originalBulkPoint ζ x p c q τ n‖,
          compactOrbit next (originalBulkPoint ζ x p c q τ n) k =
            compactOrbit oldNext (originalBulkPoint ζ x p c q τ n) k) ∧
        IsActualAdiabaticBlock ζ a C₂ K B next (originalBulkPoint ζ x p c q τ n) (f n)) ∧
      (∀ᶠ n : ℕ in atTop, ∀ k ≤ macroCount a ‖originalBulkPoint ζ x p c q τ n‖,
        correctedCompactQ (compactOrbit next (originalBulkPoint ζ x p c q τ n)) k =
          correctedCompactQ (compactOrbit oldNext (originalBulkPoint ζ x p c q τ n)) k ∧
        originalBulkSchwarzPhaseError next (originalBulkPoint ζ x p c q τ n) (x n) k =
          originalBulkSchwarzPhaseError oldNext (originalBulkPoint ζ x p c q τ n) (x n) k) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
        ∀ k ≤ macroCount a ‖originalBulkPoint ζ x p c q τ n‖,
          ‖originalBulkSchwarzPhaseError next (originalBulkPoint ζ x p c q τ n) (x n) k‖ < ε) := by
  obtain ⟨ζ, R, a, C, K, B, P, w, x, N₀, p, c, q, τ, oldNext, f,
    hζ, hζsmall, hR, ha, hC, hK, hB, hP, hcompact, hsub, hm, hback,
    hparent, hNorm, hIm, hdefect, hcount, hratio, hQ, hphase, hphaseUniform,
    hOriginalQ, hFrequency, hOriginalPhase⟩ := exists_original_bulk_epsilon_phase_block
  obtain ⟨N, C₂, next, hN, hC₂, hBridge⟩ := exists_angular_selector_preserving_old_blocks
    (bulkOuter ζ) (bulkOuter_compact ζ) (bulkOuter_domain hζ hζsmall) Subset.rfl
  have hCompatible : ∀ᶠ n : ℕ in atTop, N ≤ ‖originalBulkPoint ζ x p c q τ n‖ ∧
      (∀ k < macroCount a ‖originalBulkPoint ζ x p c q τ n‖,
        next (compactOrbit oldNext (originalBulkPoint ζ x p c q τ n) k) =
          oldNext (compactOrbit oldNext (originalBulkPoint ζ x p c q τ n) k)) ∧
      (∀ k ≤ macroCount a ‖originalBulkPoint ζ x p c q τ n‖,
        compactOrbit next (originalBulkPoint ζ x p c q τ n) k =
          compactOrbit oldNext (originalBulkPoint ζ x p c q τ n) k) ∧
      IsActualAdiabaticBlock ζ a C₂ K B next (originalBulkPoint ζ x p c q τ n) (f n) := by
    filter_upwards [hparent, hNorm.eventually_ge_atTop N] with n hn hNn
    exact ⟨hNn, hBridge a C K B oldNext _ (f n) hNn hn.2.2.2.2⟩
  have hSame : ∀ᶠ n : ℕ in atTop, ∀ k ≤ macroCount a ‖originalBulkPoint ζ x p c q τ n‖,
      correctedCompactQ (compactOrbit next (originalBulkPoint ζ x p c q τ n)) k =
        correctedCompactQ (compactOrbit oldNext (originalBulkPoint ζ x p c q τ n)) k ∧
      originalBulkSchwarzPhaseError next (originalBulkPoint ζ x p c q τ n) (x n) k =
        originalBulkSchwarzPhaseError oldNext (originalBulkPoint ζ x p c q τ n) (x n) k := by
    filter_upwards [hCompatible] with n hn k hk
    refine ⟨correctedCompactQ_prefix_congr (fun j hj => hn.2.2.1 j (hj.trans hk)), ?_⟩
    simp only [originalBulkSchwarzPhaseError, hn.2.2.1 k hk]
  have hNewPhase : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      ∀ k ≤ macroCount a ‖originalBulkPoint ζ x p c q τ n‖,
        ‖originalBulkSchwarzPhaseError next (originalBulkPoint ζ x p c q τ n) (x n) k‖ < ε := by
    intro ε hε
    filter_upwards [hSame, hOriginalPhase ε hε] with n hn hp k hk
    rw [(hn k hk).2]
    exact hp k hk
  exact ⟨ζ, R, a, C, K, B, P, N, C₂, w, x, N₀, p, c, q, τ, oldNext, next, f,
    hζ, hζsmall, hR, ha, hC, hK, hB, hP, hN, hC₂, hcompact, hsub, hm, hback,
    hparent, hNorm, hIm, hdefect, hcount, hratio, hQ, hphase, hphaseUniform,
    hOriginalQ, hFrequency, hOriginalPhase, hCompatible, hSame, hNewPhase⟩

end WP.Analysis.PainleveOriginalClockBridge
