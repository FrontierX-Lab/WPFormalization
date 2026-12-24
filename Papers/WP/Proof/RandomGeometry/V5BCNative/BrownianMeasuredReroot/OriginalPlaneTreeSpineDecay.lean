import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeSpineEstimate
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeSpineEvent

/-! A uniform power gain over the bare probability of visiting zero. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann

theorem surviving_barrier (Q : ℤ → Forest → Prop) {p : ℝ} {L : ℤ}
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hL : 0 ≤ L)
    (hQ : ∀ x : ℤ, L < x → ∀ n, restrictedTotal (Q x) n ≤ 2 - 12 * p / (x : ℝ) ^ 2)
    (n : ℕ) {x : ℤ} (hx : 0 ≤ x) : survivingMass Q L n x ≤ barrier p L x := by
  induction n generalizing x with
  | zero =>
    simpa [survivingMass, restrictedTotal, trees] using
      (barrier_nonneg hL hx : 0 ≤ barrier p L x)
  | succ n ih =>
    rcases le_or_gt x L with h | h
    · exact (surviving_le_hit Q L _ x).trans (barrier_boundary hp hx h)
    have hx' := hL.trans_lt h
    have hi (i : Fin 3) : 0 ≤ offspring x i := by unfold offspring; omega
    rw [surviving_step Q hL h]
    refine le_trans ?_ (barrier_step hL hp hp' hx' (restricted_nonneg (Q x) n) (hQ x h n))
    refine div_le_div_of_nonneg_right (add_le_add ?_ ?_) (by norm_num)
    · exact mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun i _ => ih (hi i))
        (restricted_nonneg (Q x) n)
    · exact mul_le_mul (Finset.sum_le_sum fun i _ => restricted_floor (offspring x i) n)
        (ih hx) (restricted_nonneg _ _) (Finset.sum_nonneg fun _ _ => base_nonneg _)

theorem survival_decay (Q : ℤ → Forest → Prop) {p : ℝ} {L : ℤ}
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hL : 0 ≤ L)
    (hQ : ∀ x : ℤ, L < x → ∀ n, restrictedTotal (Q x) n ≤ 2 - 12 * p / (x : ℝ) ^ 2)
    (F : Finset Forest) {x : ℤ} (hx : 0 ≤ x) :
    (∑ t ∈ F, markedMass (fun u => survives Q L u x) t) ≤
      4 / (((x : ℝ) + 1) * (x + 2)) * (((L : ℝ) + 1) / (x + 1)) ^ p := by
  let n := F.sup BinaryTree.numNodes + 1
  have h : F ⊆ trees n := by
    intro t ht
    exact mem_trees (Nat.lt_succ_of_le (Finset.le_sup (f := BinaryTree.numNodes) ht))
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg h (fun t _ _ => marked_nonneg _ t)) ?_
  refine (surviving_barrier Q hp hp' hL hQ n hx).trans ?_
  have hx' : (0 : ℝ) ≤ x := by exact_mod_cast hx
  have hL' : (0 : ℝ) ≤ L := by exact_mod_cast hL
  rw [barrier, hit_formula hx, spineFactor, spineFactor, Real.rpow_neg (by positivity),
    Real.rpow_neg (by positivity), Real.div_rpow (by positivity) (by positivity)]
  exact le_of_eq (by simp only [div_eq_mul_inv, inv_inv]; ring)

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann
