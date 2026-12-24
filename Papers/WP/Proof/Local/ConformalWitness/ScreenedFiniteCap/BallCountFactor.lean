import Papers.WP.Proof.Local.FrameCosetBorel.States
import Papers.WP.Proof.Local.Targets.ClassicalQuotientBall

/-! A uniformly bounded count that is constant on actual pointed-ball fibres
has a Borel representative on the full compact GHP space. No measurable
selection of a marked surface from a measured ball is needed. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000

open Set MeasureTheory Finset
open scoped NNReal

namespace WP.V5.Local.ConformalWitness.ScreenedFiniteCap

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Statements
open WP.V5.MeasuredGeometry

theorem boundedCount_factors_through_quotientBall
    (C : QuotientClassicalGeometry) (r : ℝ≥0) (M : ℕ)
    (c : SurfaceGroup → ℕ) (hc : Measurable c)
    (hM : ∀ Γ, c Γ ≤ M)
    (hFib : ∀ Γ Δ, quotientBall C Γ r = quotientBall C Δ r → c Γ = c Δ) :
    ∃ f : CompactGHP → ℕ, Measurable f ∧ (∀ x, f x ≤ M) ∧
      ∀ Γ, f (quotientBall C Γ r) = c Γ := by
  classical
  let := WP.V5.Local.FrameCoset.actual_surfaceGroup_standardBorel
  let := compactGHP_polish
  let Q (Γ : SurfaceGroup) := quotientBall C Γ r
  have hQ : Measurable Q := measurable_quotientBall C r
  let A (j : ℕ) : Set SurfaceGroup := {Γ | j < c Γ}
  have hA (j : ℕ) : MeasurableSet (A j) := measurableSet_lt measurable_const hc
  have hB (j : ℕ) : ∃ B : Set CompactGHP, Q '' A j ⊆ B ∧
      Disjoint (Q '' (A j)ᶜ) B ∧ MeasurableSet B := by
    apply AnalyticSet.measurablySeparable ((hA j).analyticSet_image hQ)
      ((hA j).compl.analyticSet_image hQ)
    rw [Set.disjoint_left]
    rintro x ⟨Γ, hΓ, hΓx⟩ ⟨Δ, hΔ, hΔx⟩
    exact hΔ (by
      change j < c Δ
      rw [← hFib Γ Δ (hΓx.trans hΔx.symm)]
      exact hΓ)
  choose B hB₁ hB₂ hB₃ using hB
  have hExact (Γ : SurfaceGroup) (j : ℕ) : Q Γ ∈ B j ↔ j < c Γ := by
    constructor
    · intro h
      by_contra hn
      exact (Set.disjoint_left.mp (hB₂ j)) ⟨Γ, hn, rfl⟩ h
    · exact fun h => hB₁ j ⟨Γ, h, rfl⟩
  let f (x : CompactGHP) := ∑ j ∈ Finset.range M, if x ∈ B j then (1 : ℕ) else 0
  refine ⟨f, ?_, ?_, ?_⟩
  · apply Finset.measurable_sum
    intro j _
    exact measurable_const.piecewise (hB₃ j) measurable_const
  · intro x
    calc
      f x ≤ ∑ j ∈ Finset.range M, (1 : ℕ) :=
        Finset.sum_le_sum fun j _ => by split_ifs <;> simp
      _ = M := by simp
  · intro Γ
    change f (Q Γ) = c Γ
    simp only [f, hExact]
    rw [← Finset.sum_filter]
    have he : (Finset.range M).filter (fun j => j < c Γ) = Finset.range (c Γ) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range]
      have hh := hM Γ
      omega
    rw [he]
    simp

end WP.V5.Local.ConformalWitness.ScreenedFiniteCap
