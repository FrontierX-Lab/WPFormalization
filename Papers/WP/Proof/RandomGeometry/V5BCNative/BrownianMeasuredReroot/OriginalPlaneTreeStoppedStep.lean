import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeStoppedTests
import Batteries.Tactic.OpenPrivate

/-! At the uppermost active scale all lower tests are still running.
Their joint survival mass has the same one-step upper bound. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann

open private pairTree pairTree_inj from
  Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeSpineEvent

variable {B x : ℤ} {k : ℕ}

private theorem stopped_split (Q : ℤ → Forest → Prop) (hB : 0 < B)
    (hx : 2 * layer B k < x) (i : Fin 3) (l r : Forest) :
    markedMass (stopped Q B (k + 1) x) (.node i l r) ≤
      (markedMass (stopped Q B (k + 1) (offspring x i)) l *
          markedMass (localTest Q (layer B k) x) r +
        markedMass (fun t => 0 < floorLabel t (offspring x i)) l *
          markedMass (stopped Q B (k + 1) x) r) / 12 := by
  have h₁ := mul_nonneg (marked_nonneg (stopped Q B (k + 1) (offspring x i)) l)
    (marked_nonneg (localTest Q (layer B k) x) r)
  have h₂ := mul_nonneg (marked_nonneg (fun t => 0 < floorLabel t (offspring x i)) l)
    (marked_nonneg (stopped Q B (k + 1) x) r)
  rw [markedMass]
  split
  · next h =>
    rw [node_weight]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    rcases stopped_node hB hx h with ⟨hl, hr⟩ | ⟨hl, hr⟩
    · refine le_trans ?_ (le_add_of_nonneg_right h₂)
      simp [markedMass, hl, hr]
    · refine le_trans ?_ (le_add_of_nonneg_left h₁)
      simp [markedMass, hl, hr]
  exact div_nonneg (add_nonneg h₁ h₂) (by norm_num)

theorem stopped_step (Q : ℤ → Forest → Prop) (hB : 0 < B)
    (hx : 2 * layer B k < x) (n : ℕ) :
    stoppedMass Q B (k + 1) (n + 1) x ≤
      ((∑ i : Fin 3, stoppedMass Q B (k + 1) n (offspring x i)) *
          restrictedTotal (localTest Q (layer B k) x) n +
        (∑ i : Fin 3, restrictedTotal (fun t => 0 < floorLabel t (offspring x i)) n) *
          stoppedMass Q B (k + 1) n x) / 12 := by
  have hn : (BinaryTree.nil : Forest) ∉ (Finset.univ ×ˢ trees n ×ˢ trees n).image pairTree := by
    simp [pairTree]
  have he : trees (n + 1) =
      insert BinaryTree.nil ((Finset.univ ×ˢ trees n ×ˢ trees n).image pairTree) := rfl
  have hz : markedMass (stopped Q B (k + 1) x) .nil = 0 := by
    have := layer_pos hB k
    simp [markedMass, stopped, floorLabel, show ¬x ≤ 0 by omega]
  rw [stoppedMass, restrictedTotal, he, Finset.sum_insert hn,
    Finset.sum_image pairTree_inj.injOn, hz, zero_add, Finset.sum_product,
    Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.sum_product]
  refine le_trans (Finset.sum_le_sum fun l _ =>
    Finset.sum_le_sum fun r _ => stopped_split Q hB hx i l r) ?_
  simp only [stoppedMass, restrictedTotal, ← Finset.sum_div, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.sum_mul]
  exact le_rfl

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann
