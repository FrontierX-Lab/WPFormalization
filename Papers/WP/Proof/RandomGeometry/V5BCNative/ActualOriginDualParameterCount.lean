import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card

/-! The angle and retained cusp width parameters on one finite physical-tree
stratum have the dimension read from its original vertex valences. -/

noncomputable section
set_option autoImplicit false
open scoped BigOperators

namespace WP.V5.Brownian.BC

/-- The physical angle and retained width parameter count loses one dimension
for each unit of excess valence in the original dual tree. -/
theorem actual_origin_dual_parameter_count
    {ι κ : Type*} [Fintype ι] [Fintype κ] (d : ι → ℕ) (m : κ → ℕ) (edges : ℕ)
    (hd : ∀ i, 3 ≤ d i) (hm : ∀ j, 1 ≤ m j)
    (hTree : edges + 1 = Fintype.card ι + Fintype.card κ)
    (hDegree : (∑ i, d i) + (∑ j, m j) = 2 * edges) :
    let parameters := (∑ i, (d i - 1)) + (∑ j, (m j - 1))
    let excess := (∑ i, (d i - 3)) + (∑ j, (m j - 1))
    Fintype.card ι + 2 ≤ Fintype.card κ ∧
    parameters + excess + 4 = 2 * Fintype.card κ ∧
    ((∃ i, 3 < d i) ∨ (∃ j, 1 < m j) → parameters < 2 * Fintype.card κ - 4) := by
  classical
  intro parameters excess
  have hSum (a : ℕ) (ha : ∀ i, a ≤ d i) :
      (∑ i, (d i - a)) + a * Fintype.card ι = ∑ i, d i := by
    calc
      (∑ i, (d i - a)) + a * Fintype.card ι = (∑ i, (d i - a)) + ∑ _i : ι, a := by
        simp [mul_comm]
      _ = ∑ i, ((d i - a) + a) := Finset.sum_add_distrib.symm
      _ = ∑ i, d i := Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (ha i)
  have hSumM : (∑ j, (m j - 1)) + Fintype.card κ = ∑ j, m j := by
    calc
      (∑ j, (m j - 1)) + Fintype.card κ = (∑ j, (m j - 1)) + ∑ _j : κ, (1 : ℕ) := by
        simp
      _ = ∑ j, ((m j - 1) + 1) := Finset.sum_add_distrib.symm
      _ = ∑ j, m j := Finset.sum_congr rfl fun j _ => Nat.sub_add_cancel (hm j)
  have hEx : excess + 3 * Fintype.card ι + Fintype.card κ = 2 * edges := by
    have h := hSum 3 hd
    dsimp only [excess]
    omega
  have hPar : parameters + Fintype.card ι + Fintype.card κ = 2 * edges := by
    have h := hSum 1 (fun i => (by decide : 1 ≤ 3).trans (hd i))
    dsimp only [parameters]
    omega
  refine ⟨by omega,by omega,?_⟩
  intro h
  have hPositive : 0 < excess := by
    rcases h with ⟨i,hi⟩ | ⟨j,hj⟩
    · have hBound : d i - 3 ≤ ∑ k, (d k - 3) :=
        Finset.single_le_sum (fun k _ => Nat.zero_le (d k - 3)) (Finset.mem_univ i)
      dsimp only [excess]
      omega
    · have hBound : m j - 1 ≤ ∑ k, (m k - 1) :=
        Finset.single_le_sum (fun k _ => Nat.zero_le (m k - 1)) (Finset.mem_univ j)
      dsimp only [excess]
      omega
  omega

end WP.V5.Brownian.BC
