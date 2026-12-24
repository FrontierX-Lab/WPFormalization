import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeVisibleBarrier

/-! Critical mass on all finite trees and the Dirichlet uniqueness argument. -/

noncomputable section
set_option autoImplicit false
open Filter
open scoped Topology
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Visibility

def mean (H R x : ℤ) : ℝ := ∑' t : Forest, treeWeight t * (visible H R t x : ℝ)

theorem cofinal : Tendsto trees atTop atTop := by
  refine tendsto_atTop.mpr fun F => ?_
  filter_upwards [eventually_gt_atTop (F.sup BinaryTree.numNodes)] with n hn
  intro t ht
  exact mem_trees ((Finset.le_sup (f := BinaryTree.numNodes) ht).trans_lt hn)

theorem mass_limit : Tendsto massAt atTop (𝓝 2) := by
  have h : Tendsto (fun F : Finset Forest => ∑ t ∈ F, treeWeight t) atTop (𝓝 2) :=
    treeWeight_sum
  change Tendsto (fun n => massAt n) atTop (𝓝 2)
  simpa only [massAt, trunc, mul_one, Function.comp_def] using h.comp cofinal

theorem first_limit {H R x : ℤ} (hr : 0 < R) (hR : R < H) (hx : 0 ≤ x) (hx' : x ≤ H) :
    Tendsto (fun n => firstAt H R n x) atTop (𝓝 (mean H R x)) := by
  have hf : Summable (fun t : Forest => treeWeight t * (visible H R t x : ℝ)) := by
    refine summable_of_sum_le (c := green H R x)
      (fun t => mul_nonneg (treeWeight_pos t).le (Nat.cast_nonneg _)) ?_
    intro F
    obtain ⟨n, hn⟩ := (tendsto_atTop.mp cofinal F).exists
    exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg hn
      (fun t _ _ => mul_nonneg (treeWeight_pos t).le (Nat.cast_nonneg _)))
      (moments_le hr hR n hx hx').1
  have h : Tendsto (fun F : Finset Forest =>
      ∑ t ∈ F, treeWeight t * (visible H R t x : ℝ)) atTop (𝓝 (mean H R x)) := hf.hasSum
  exact h.comp cofinal

theorem mean_eqn {H R x : ℤ} (hr : 0 < R) (hR : R < H) (hx : 0 < x ∧ x < H) :
    mean H R x = source R x +
      (2 * (∑ i : Fin 3, mean H R (offspring x i)) + 3 * (2 * mean H R x)) / 12 := by
  have ht := first_limit hr hR hx.1.le hx.2.le
  have hf := tendsto_finsetSum Finset.univ (fun i _ =>
    first_limit (x := offspring x i) hr hR (by unfold offspring; omega)
      (by unfold offspring; omega))
  have h := (tendsto_const_nhds (x := source R x) (f := atTop)).add
    (((mass_limit.mul hf).add ((mass_limit.mul ht).const_mul 3)).div_const 12)
  exact tendsto_nhds_unique (ht.comp (tendsto_add_atTop_nat 1))
    (h.congr fun n => (first_step H R n hx).symm)

private theorem line_unique {H : ℤ} (hH : 1 ≤ H) (f : ℤ → ℝ) (hz : f 0 = 0) (hh : f H = 0)
    (h : ∀ y : ℤ, 0 < y → y < H → f (y + 1) = 2 * f y - f (y - 1))
    {x : ℤ} (hx : 0 ≤ x) (hx' : x ≤ H) : f x = 0 := by
  have hi (n : ℕ) (hn : (n : ℤ) < H) :
      f n = n * f 1 ∧ f (n + 1) = ((n : ℝ) + 1) * f 1 := by
    induction n with
    | zero => simp [hz]
    | succ n ih =>
      push_cast at hn ⊢
      specialize ih (by omega)
      rw [h _ (by omega : 0 < (n : ℤ) + 1) hn, add_sub_cancel_right]
      exact ⟨ih.2, by linarith only [ih.1, ih.2]⟩
  have hl (y : ℤ) (hy : 0 ≤ y) (hy' : y ≤ H) : f y = y * f 1 := by
    rcases eq_or_lt_of_le hy with he | he
    · simp [← he, hz]
    have hh' := (hi (y - 1).toNat (by omega)).2
    rw [show ((y - 1).toNat : ℤ) + 1 = y by omega,
      show ((y - 1).toNat : ℝ) + 1 = y by exact_mod_cast (show ((y - 1).toNat : ℤ) + 1 = y by
        omega)] at hh'
    exact hh'
  have hf : f 1 = 0 := (mul_eq_zero.mp ((hl H (by omega) le_rfl).symm.trans hh)).resolve_left
    (by exact_mod_cast (show H ≠ 0 by omega))
  rw [hl x hx hx', hf, mul_zero]

theorem mean_exact {H R x : ℤ} (hr : 0 < R) (hR : R < H) (hx : 0 ≤ x) (hx' : x ≤ H) :
    mean H R x = green H R x := by
  have hH : (H : ℝ) ≠ 0 := by exact_mod_cast (show H ≠ 0 by omega)
  refine sub_eq_zero.mp (line_unique (show 1 ≤ H by omega)
    (fun y => mean H R y - green H R y) ?_ ?_ ?_ hx hx')
  · have hz : ¬(0 < (0 : ℤ) ∧ 0 < H) := by omega
    simp [mean, visible_zero hz, green, gap, cap, hr.le]
    ring
  · have hz : ¬(0 < H ∧ H < H) := by omega
    simp [mean, visible_zero hz, green, gap, not_le.mpr hR, hH]
  · intro y hy hy'
    have h₁ := mean_eqn hr hR ⟨hy, hy'⟩
    have h₂ := green_equation H R y
    rw [child_sum] at h₁ h₂
    linarith only [h₁, h₂]

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Visibility
