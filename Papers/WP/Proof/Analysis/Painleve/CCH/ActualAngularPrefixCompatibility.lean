import Papers.WP.Proof.Analysis.Painleve.CCH.ActualCompactReturnUniqueness

/-! A genuine Angular supplier agrees with the old selector on every certified old prefix. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace WP.Analysis.PainleveOriginalClockBridge
open Complex Set Filter Metric MeasureTheory Finset
open PainleveClockBootstrap PainleveAngularReturn PainleveBulkAdiabatic PainleveCompactReturn
open PainlevePositivePrefix PainleveNativeActual PainleveNativeEnergy PainleveBorel
open scoped _root_.Topology

lemma compactOrbit_prefix_eq {oldNext next : ℂ → ℂ} {x : ℂ} {m : ℕ}
    (hNext : ∀ k < m, next (compactOrbit oldNext x k) = oldNext (compactOrbit oldNext x k)) :
    ∀ k ≤ m, compactOrbit next x k = compactOrbit oldNext x k := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    rw [compactOrbit_succ, compactOrbit_succ, ih (by omega), hNext k (by omega)]

lemma correctedCompactQ_prefix_congr {X Y : ℕ → ℂ} {m : ℕ}
    (h : ∀ k ≤ m, X k = Y k) : correctedCompactQ X m = correctedCompactQ Y m := by
  have hs : (∑ k ∈ range m, compactReturnLineIntegral (upperEnergy (X k))
      (upperEnergy (X (k + 1)))) =
      ∑ k ∈ range m, compactReturnLineIntegral (upperEnergy (Y k))
        (upperEnergy (Y (k + 1))) := by
    apply sum_congr rfl
    intro k hk
    rw [h k (by have hh := mem_range.mp hk; omega),
      h (k + 1) (by have hh := mem_range.mp hk; omega)]
  simp only [correctedCompactQ, h m le_rfl, hs]

/-- The SAME old slow flow and corrected-Q are transported along pointwise equal actual orbits. -/
lemma adiabatic_block_of_same_prefix {ζ a C K B D : ℝ} {oldNext next : ℂ → ℂ}
    {x : ℂ} {f : PrefixSpace} (hb : IsActualAdiabaticBlock ζ a C K B oldNext x f)
    (hEq : ∀ k ≤ macroCount a ‖x‖, compactOrbit next x k = compactOrbit oldNext x k)
    (hStep : ∀ k < macroCount a ‖x‖,
      ActualCompactStep D (compactOrbit next x k) (compactOrbit next x (k + 1))) :
    IsActualAdiabaticBlock ζ a D K B next x f := by
  refine ⟨hb.1, hb.2.1, ?_, hStep, ?_, ?_⟩
  · intro k hk
    rw [hEq k hk]
    exact hb.2.2.1 k hk
  · intro k hk
    rw [hEq k hk]
    exact hb.2.2.2.2.1 k hk
  · intro k hk
    rw [correctedCompactQ_prefix_congr (fun j hj => hEq j (hj.trans hk)),
      correctedCompactQ_prefix_congr (fun j hj => hEq j (hj.trans (by omega)))]
    exact hb.2.2.2.2.2 k hk

/-- The selector is chosen once on K, and every certified old block supplies its actual guards. -/
theorem exists_angular_selector_preserving_old_blocks (K₀ : Set ℂ) (hK₀ : IsCompact K₀)
    (hD : K₀ ⊆ compactReturnDomain) {ζ : ℝ} (hOuter : bulkOuter ζ ⊆ K₀) :
    ∃ (N C₂ : ℝ) (next : ℂ → ℂ), 2 ≤ N ∧ 0 < C₂ ∧
      ∀ (a C K B : ℝ) (oldNext : ℂ → ℂ) (x : ℂ) (f : PrefixSpace),
        N ≤ ‖x‖ → IsActualAdiabaticBlock ζ a C K B oldNext x f →
        (∀ k < macroCount a ‖x‖,
          next (compactOrbit oldNext x k) = oldNext (compactOrbit oldNext x k)) ∧
        (∀ k ≤ macroCount a ‖x‖, compactOrbit next x k = compactOrbit oldNext x k) ∧
        IsActualAdiabaticBlock ζ a C₂ K B next x f := by
  obtain ⟨ap, Mp, R, T, C₂, V, next, _hap, _hMp, _hR, _hT, hC₂, _hV, hNext, _hBack⟩ :=
    exists_actual_angular_compact_next K₀ hK₀ hD
  let N := max 2 (2 * angularThreshold T R (1 / 32))
  refine ⟨N, C₂, next, le_max_left _ _, hC₂, ?_⟩
  intro a C K B oldNext x f hN hb
  have hThreshold : 2 * angularThreshold T R (1 / 32) ≤ ‖x‖ :=
    (le_max_right _ _).trans hN
  have hReady (k : ℕ) (hk : k < macroCount a ‖x‖) :
      ActualCompactStep C₂ (compactOrbit oldNext x k) (next (compactOrbit oldNext x k)) := by
    have hg := hb.2.2.1 k hk.le
    obtain ⟨fp, _hfp, _hp, hs, _hFirst, _hPath, _hX, _hS⟩ := hNext (1 / 32)
      (by norm_num) (by norm_num) _ (hOuter hg.2.1)
      (by linarith [hg.2.2.1]) (by nlinarith [hg.2.2.2.1, hg.2.2.2.2]) hg.1
    exact hs
  have hEqNext : ∀ k < macroCount a ‖x‖,
      next (compactOrbit oldNext x k) = oldNext (compactOrbit oldNext x k) := by
    intro k hk
    have he := actual_compact_step_endpoint_unique (hReady k hk) (hb.2.2.2.1 k hk)
    simpa only [compactOrbit_succ] using he
  have hEq := compactOrbit_prefix_eq hEqNext
  refine ⟨hEqNext, hEq, adiabatic_block_of_same_prefix hb hEq ?_⟩
  intro k hk
  rw [hEq k hk.le, hEq (k + 1) (by omega), compactOrbit_succ]
  simpa only [hEqNext k hk] using hReady k hk

/-- Restriction preserves the original count/scale and all the certified common prefix points. -/
lemma common_prefix_smaller_time {a b : ℝ} (hba : b ≤ a) {oldNext next : ℂ → ℂ} {x : ℂ}
    (hEq : ∀ k ≤ macroCount a ‖x‖, compactOrbit next x k = compactOrbit oldNext x k) :
    ∀ k ≤ macroCount b ‖x‖, compactOrbit next x k = compactOrbit oldNext x k := by
  intro k hk
  apply hEq k
  exact hk.trans (Nat.floor_mono (mul_le_mul_of_nonneg_right hba (norm_nonneg x)))

end WP.Analysis.PainleveOriginalClockBridge
