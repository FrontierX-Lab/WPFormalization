import Papers.WP.Proof.RandomGeometry.V5BCNative.BCFiniteBridgeCycleLemma
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-! The probability identity for an integer walk ending at `-1`,
as used before conditioning the finite Galton–Watson exploration. -/

set_option autoImplicit false

open MeasureTheory Set
open scoped ENNReal

namespace WP.V5.Brownian.BC

/-- A word is read through its periodic extension to natural time indices. -/
def bridgeWordWalk {n : ℕ} [NeZero n] (x : Fin n → ℤ) (length : ℕ) : ℤ :=
  ∑ k ∈ Finset.range length, x (Fin.ofNat n k)

/-- Integer words ending at `-1` whose proper running sums are nonnegative. -/
def firstPassageWord (n : ℕ) [NeZero n] : Set (Fin n → ℤ) :=
  {x | bridgeWordWalk x n = -1 ∧ ∀ m : Fin n, 0 ≤ bridgeWordWalk x m.val}

private def shiftWord {n : ℕ} [NeZero n] (i : Fin n) (x : Fin n → ℤ) : Fin n → ℤ :=
  fun k => x (i + k)

private theorem shiftWord_walk {n : ℕ} [NeZero n] (i : Fin n) (x : Fin n → ℤ) (m : ℕ) :
    bridgeWordWalk (shiftWord i x) m =
      ∑ k ∈ Finset.range m, (fun j => x (Fin.ofNat n j)) ((i.val + k) % n) := by
  apply Finset.sum_congr rfl
  intro k _
  apply congrArg x
  apply Fin.ext
  change (i.val + k % n) % n = (i.val + k) % n % n
  rw [Nat.mod_mod, Nat.add_mod_mod]

/-- A full traversal of the finite word is its ordinary sum. -/
theorem bridgeWordWalk_length {n : ℕ} [NeZero n] (x : Fin n → ℤ) :
    bridgeWordWalk x n = ∑ k, x k := by
  unfold bridgeWordWalk
  calc
    _ = ∑ k : Fin n, x (Fin.ofNat n k.val) := (Fin.sum_univ_eq_sum_range _ _).symm
    _ = _ := Finset.sum_congr rfl fun k _ =>
      congrArg x (Fin.ext (Nat.mod_eq_of_lt k.isLt))

private theorem shiftWord_ends {n : ℕ} [NeZero n] (i : Fin n) (x : Fin n → ℤ) :
    bridgeWordWalk (shiftWord i x) n = bridgeWordWalk x n := by
  rw [bridgeWordWalk_length, bridgeWordWalk_length]
  exact Equiv.sum_comp (Equiv.addLeft i) x

/-- Kemperman's `-1` bridge factor on the actual product law of (n)
independent integer increments. The distribution of each increment is arbitrary. -/
theorem firstPassageWord_probability_mul {n : ℕ} [NeZero n]
    (μ : Measure ℤ) [IsProbabilityMeasure μ] :
    let ν := Measure.pi (fun _ : Fin n => μ)
    (n : ℝ≥0∞) * ν (firstPassageWord n) = ν {x | bridgeWordWalk x n = -1} := by
  classical
  intro ν
  let A (i : Fin n) := shiftWord i ⁻¹' firstPassageWord n
  have hUnique (x : Fin n → ℤ) (hx : bridgeWordWalk x n = -1) : ∃! i, x ∈ A i := by
    obtain ⟨i, hi, hu⟩ := bridge_existsUnique_nonnegative_rotated_sums (NeZero.pos n)
      (fun j => x (Fin.ofNat n j)) hx
    have hEquiv (j : Fin n) : x ∈ A j ↔ ∀ m : Fin n,
        0 ≤ ∑ k ∈ Finset.range m.val, (fun l => x (Fin.ofNat n l)) ((j.val + k) % n) := by
      change (bridgeWordWalk (shiftWord j x) n = -1 ∧
        ∀ m : Fin n, 0 ≤ bridgeWordWalk (shiftWord j x) m.val) ↔ _
      simp only [shiftWord_ends, hx, true_and, shiftWord_walk]
    exact ⟨i, (hEquiv i).mpr hi, fun j hj => hu j ((hEquiv j).mp hj)⟩
  have hEnd (i : Fin n) (x : Fin n → ℤ) (hx : x ∈ A i) : bridgeWordWalk x n = -1 := by
    change bridgeWordWalk (shiftWord i x) n = -1 ∧ _ at hx
    exact (shiftWord_ends i x).symm.trans hx.1
  have hUnion : (⋃ i, A i) = {x | bridgeWordWalk x n = -1} := by
    ext x
    exact ⟨fun h => (mem_iUnion.mp h).elim fun i hi => hEnd i x hi,
      fun hx => let ⟨i, hi, _⟩ := hUnique x hx; mem_iUnion.mpr ⟨i, hi⟩⟩
  have hDisj : Pairwise (fun i j => Disjoint (A i) (A j)) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro x hi hj
    obtain ⟨k, _, hOnly⟩ := hUnique x (hEnd i x hi)
    exact hij ((hOnly i hi).trans (hOnly j hj).symm)
  have hMeas (i : Fin n) : MeasurableSet (A i) :=
    (countable_univ.mono (subset_univ _)).measurableSet
  have hMass (i : Fin n) : ν (A i) = ν (firstPassageWord n) := by
    have hPres : MeasurePreserving (shiftWord i) ν ν := by
      let e : Fin n ≃ Fin n := Equiv.addLeft i
      exact (measurePreserving_piCongrLeft (fun _ : Fin n => μ) e).symm
    have hGood : MeasurableSet (firstPassageWord n) :=
      (countable_univ.mono (subset_univ _)).measurableSet
    exact hPres.measure_preimage hGood.nullMeasurableSet
  rw [← hUnion, measure_iUnion hDisj hMeas]
  simp only [hMass, tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]

end WP.V5.Brownian.BC
