import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeTrap
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeAscentGain

/-! Count candidate endpoints for a decreasing route to level zero.
A locked root must be entered by descent from a preceding corner, so a
blocking first child rules out every later child. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width

def passChild (locked : Bool) (i : Fin 3) (x : ℤ) (l : Forest) : Prop :=
  locked = true → i = 1 → ¬Trap x l

open _root_.Classical in
def candidate : Forest → ℤ → Bool → ℕ
  | .nil, x, _ => if x = 0 then 1 else 0
  | .node i l r, x, locked =>
    if 0 < x then candidate l (offspring x i) (i == 1) +
      if passChild locked i x l then candidate r x false else 0
    else if x = 0 then 1 else 0

def demand (n : ℕ) (x : ℤ) (locked : Bool) : ℝ :=
  ∑ t ∈ trees n, treeWeight t * candidate t x locked

def allowance (n : ℕ) (x : ℤ) (locked : Bool) : ℝ :=
  ∑ i : Fin 3, restrictedTotal (passChild locked i x) n

theorem candidate_zero (t : Forest) (locked : Bool) : candidate t 0 locked = 1 := by
  cases t <;> simp [candidate]

theorem demand_nonneg (n : ℕ) (x : ℤ) (locked : Bool) : 0 ≤ demand n x locked := by
  refine Finset.sum_nonneg fun t _ => mul_nonneg (treeWeight_pos t).le (Nat.cast_nonneg _)

theorem demand_zero (n : ℕ) (locked : Bool) : demand n 0 locked ≤ 2 := by
  simp only [demand, candidate_zero, Nat.cast_one, mul_one]
  rw [← treeWeight_sum.tsum_eq]
  exact treeWeight_sum.summable.sum_le_tsum _ (fun t _ => (treeWeight_pos _).le)

theorem allowance_le (n : ℕ) (x : ℤ) (locked : Bool) : allowance n x locked ≤ 6 := by
  refine (Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    restricted_total_le_two (passChild locked i x) n).trans ?_
  norm_num

theorem allowance_trap {x : ℤ} {ε : ℝ} (n : ℕ)
    (h : ∃ F : Finset Forest, (∀ u ∈ F, Trap x u) ∧ ε ≤ ∑ u ∈ F, treeWeight u) :
    allowance n x true ≤ 6 - ε := by
  obtain ⟨F, hf, hh⟩ := h
  have ht := excluded_mass (P := passChild true 1 x) (F := F)
    (fun t ht hp => hp rfl rfl (hf t ht)) n
  rw [allowance, Fin.sum_univ_three]
  linarith only [ht, hh, restricted_total_le_two (passChild true 0 x) n,
    restricted_total_le_two (passChild true 2 x) n]

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width
