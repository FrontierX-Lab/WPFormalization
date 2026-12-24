import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeTurnTrack

/-! A union bound over the possible starting corners. The weight
of every tree is preserved by each of the rotations in the sum. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width

def someTurn (P : Forest → Prop) (L : ℕ) (t : Forest) : Prop :=
  ∃ k < L, P (turnRoot^[k] t)

theorem treeWeight_turn (k : ℕ) (t : Forest) : treeWeight (turnRoot^[k] t) = treeWeight t := by
  rw [treeWeight, treeWeight, turns_size]

theorem turn_bound {P : Forest → Prop} {M : ℝ}
    (h : ∀ G : Finset Forest, ∑ u ∈ G, markedMass P u ≤ M) (L : ℕ) (F : Finset Forest) :
    ∑ t ∈ F, markedMass (someTurn P L) t ≤ L * M := by
  classical
  have hf (t : Forest) :
      markedMass (someTurn P L) t ≤ ∑ k ∈ Finset.range L, markedMass P (turnRoot^[k] t) := by
    by_cases ht : someTurn P L t
    · rw [markedMass, ite_eq_left ht]
      obtain ⟨k, hk, hv⟩ := ht
      refine le_trans ?_ (Finset.single_le_sum (f := fun i => markedMass P (turnRoot^[i] t))
        (fun i _ => marked_nonneg _ _) (Finset.mem_range.mpr hk))
      rw [markedMass, ite_eq_left hv, treeWeight_turn]
    rw [markedMass, ite_eq_right ht]
    exact Finset.sum_nonneg fun _ _ => marked_nonneg _ _
  refine (Finset.sum_le_sum (s := F) fun t _ => hf t).trans ?_
  rw [Finset.sum_comm]
  have hb (k : ℕ) : ∑ t ∈ F, markedMass P (turnRoot^[k] t) ≤ M := by
    rw [← Finset.sum_image (turnRoot_inj.iterate k).injOn]
    exact h _
  exact (Finset.sum_le_sum fun k _ => hb k).trans_eq (by simp)

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width
