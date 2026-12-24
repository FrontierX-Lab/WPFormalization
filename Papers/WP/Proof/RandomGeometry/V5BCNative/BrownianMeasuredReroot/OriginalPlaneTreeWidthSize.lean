import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeVisibleBarrier
import Batteries.Tactic.OpenPrivate

/-! A uniform critical size tail from truncated mass and the expected number
of leaves in the truncated forest. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Visibility
open private trunc_step first_node trunc_const from
  Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeVisibleRecursion

theorem mass_rate (n : ℕ) : 2 - massAt n ≤ 4 / ((n : ℝ) + 2) := by
  induction n with
  | zero => norm_num [massAt, trunc, trees]
  | succ n ih =>
    have he : massAt (n + 1) = 1 + 3 * (massAt n * massAt n) / 12 := by
      rw [massAt, trunc_step]
      simp only [trunc_const, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      norm_num
    have h₀ : (0 : ℝ) ≤ 2 - 4 / (n + 2 : ℝ) := sub_nonneg.mpr
      ((div_le_iff₀ (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n]))
    have h₁ := pow_le_pow_left₀ h₀ (show 2 - 4 / (n + 2 : ℝ) ≤ massAt n by linarith) 2
    have h₂ : 1 - (2 - 4 / (n + 2 : ℝ)) ^ 2 / 4 ≤ 4 / ((n : ℝ) + 1 + 2) := by
      field_simp
      linarith
    rw [he, Nat.cast_succ]
    linarith only [h₁, h₂]

def leaves (t : Forest) := (t.numNodes : ℝ) + 1

theorem leaves_bound (n : ℕ) : trunc n leaves ≤ n := by
  induction n with
  | zero => simp [trunc, trees]
  | succ n ih =>
    have h (i : Fin 3) (l r : Forest) : leaves (.node i l r) = leaves l + leaves r := by
      simp [leaves, BinaryTree.numNodes]
      ring
    have hz : leaves .nil = 1 := by simp [leaves]
    rw [trunc_step, hz]
    simp only [h, first_node, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_succ]
    push_cast
    have hm := mass_bounds n
    have hl : 0 ≤ trunc n leaves :=
      Finset.sum_nonneg fun t _ => mul_nonneg (treeWeight_pos _).le (by unfold leaves; positivity)
    linarith only [mul_le_mul hm.2 ih hl (by norm_num)]

theorem size_tail (F : Finset Forest) {N : ℕ} (hN : 0 < N)
    (hF : ∀ t ∈ F, N ^ 2 < t.numNodes) :
    (∑ t ∈ F, treeWeight t) ≤ 5 / (N : ℝ) := by
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have h₁ : (∑ t ∈ F ∩ trees N, treeWeight t) * (N : ℝ) ^ 2 ≤ N := by
    rw [Finset.sum_mul]
    refine le_trans ?_ (leaves_bound N)
    refine le_trans (b := ∑ t ∈ F ∩ trees N, treeWeight t * leaves t)
      (Finset.sum_le_sum fun t ht => mul_le_mul_of_nonneg_left ?_ (treeWeight_pos t).le) ?_
    · exact le_trans (by exact_mod_cast (hF t (Finset.mem_inter.mp ht).1).le)
        (le_add_of_nonneg_right zero_le_one)
    · exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
        (fun t _ _ => mul_nonneg (treeWeight_pos t).le (by unfold leaves; positivity))
  have h₂ : (∑ t ∈ F \ trees N, treeWeight t) + massAt N ≤ 2 := by
    rw [massAt, trunc]
    simp only [mul_one]
    rw [← Finset.sum_union (Finset.sdiff_disjoint)]
    rw [← treeWeight_sum.tsum_eq]
    exact treeWeight_sum.summable.sum_le_tsum _ fun t _ => (treeWeight_pos t).le
  have h₃ : (∑ t ∈ F ∩ trees N, treeWeight t) ≤ 1 / (N : ℝ) := by
    rw [le_div_iff₀ hn]
    exact le_of_mul_le_mul_right (by rw [mul_assoc, ← sq, one_mul]; exact h₁) hn
  have h₄ : (4 : ℝ) / (N + 2 : ℝ) ≤ 4 / N := by gcongr; linarith
  have h₅ := Finset.sum_inter_add_sum_sdiff F (trees N) treeWeight
  rw [show (5 : ℝ) / N = 1 / N + 4 / N by ring]
  linarith only [h₂, h₃, h₄, h₅, mass_rate N]

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Visibility
