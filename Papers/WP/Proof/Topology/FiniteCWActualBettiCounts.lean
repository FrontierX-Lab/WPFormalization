import Papers.WP.Proof.Geometry.ActualFiniteCutNativeCW
import Papers.WP.Proof.Topology.FiniteTwoDimensionalCWSingularEuler

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set _root_.Topology

namespace WP.Topology.ActualFiniteCWCounts

/-- True rational singular Euler of the same finite CW, with H₂ retained. The two
actual index equivalences identify the cells; no Euler count is used as a definition. -/
theorem finite_cw_betti_counts {X V J : Type} [TopologicalSpace X] [T2Space X]
    (c : CWComplex (univ : Set X))
    (hFin : let _ : CWComplex (univ : Set X) := c; RelCWComplex.Finite (univ : Set X))
    (hdim : ∀ n : ℕ, 3 ≤ n → IsEmpty (c.cell n)) (hTwo : Nat.card (c.cell 2) = 1)
    (v : V ≃ c.cell 0) (e : J ≃ c.cell 1) :
    (∀ n, Module.Finite ℚ (RationalHomology.group X n)) ∧
    (∀ n, CategoryTheory.Limits.IsZero (RationalHomology.group X (n + 3))) ∧
    RationalRelativeDisk.bettiEuler X = (Nat.card V : ℤ) - Nat.card J + 1 := by
  let _ : CWComplex (univ : Set X) := c
  let _ : RelCWComplex.Finite (univ : Set X) := hFin
  obtain ⟨hf, hz, he⟩ := RationalClassicalCW.finite_two_dimensional_singular_euler X hdim
  refine ⟨hf, hz, ?_⟩
  rw [he]
  change (Nat.card (c.cell 0) : ℤ) - Nat.card (c.cell 1) + Nat.card (c.cell 2) = _
  rw [← Nat.card_congr v, ← Nat.card_congr e, hTwo]
  norm_num

end WP.Topology.ActualFiniteCWCounts
