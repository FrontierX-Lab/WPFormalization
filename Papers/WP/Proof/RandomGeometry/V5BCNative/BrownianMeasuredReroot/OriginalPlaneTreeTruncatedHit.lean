import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeTruncatedBarrier
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeWindowMass

/-! Propagate the gain at an intermediate level to all higher starting
labels by the exact critical hitting recursion. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann

variable {L B Y x : ℤ} {p η : ℝ}

theorem surviving_above (Q : ℤ → Forest → Prop) (hL : 0 ≤ L) (hB : L ≤ B) (hη : 0 ≤ η)
    (h : ∀ n, survivingMass Q L n B ≤ η * hitMass B) (n : ℕ) (hx : B ≤ x) :
    survivingMass Q L n x ≤ η * hitMass x := by
  induction n generalizing x with
  | zero =>
    simpa [survivingMass, restrictedTotal, trees] using mul_nonneg hη (hit_nonneg x)
  | succ n ih =>
    rcases hx.eq_or_lt with rfl | hlt
    · exact h _
    have hx₀ := hL.trans_lt (hB.trans_lt hlt)
    have hi (i : Fin 3) : B ≤ offspring x i := by unfold offspring; omega
    rw [surviving_step Q hL (hB.trans_lt hlt)]
    have ht := restricted_total_le_two (Q x) n
    have hu := mul_le_mul (Finset.sum_le_sum (s := Finset.univ) fun i _ => ih (hi i)) ht
      (restricted_nonneg _ _) (Finset.sum_nonneg fun i _ => mul_nonneg hη (hit_nonneg _))
    have hv := mul_le_mul (Finset.sum_le_sum (s := Finset.univ) fun i _ =>
      restricted_floor (offspring x i) n) (ih hx) (restricted_nonneg _ _)
      (Finset.sum_nonneg fun _ _ => base_nonneg _)
    refine le_trans (div_le_div_of_nonneg_right (add_le_add hu hv) (by norm_num)) ?_
    rw [← Finset.mul_sum]
    linarith only [congrArg (η * ·) (hit_harmonic hx₀)]

def gateLoss (p : ℝ) (L B Y : ℤ) : ℝ :=
  (((L : ℝ) + 1) / (B + 1)) ^ p + (((B : ℝ) + 2) / (Y + 1)) ^ 2

theorem gateLoss_nonneg (p : ℝ) (hL : 0 ≤ L) (hB : 0 ≤ B) (Y : ℤ) : 0 ≤ gateLoss p L B Y := by
  unfold gateLoss
  positivity

private theorem hit_ratio (hB : 0 ≤ B) (hY : 0 ≤ Y) :
    hitMass Y ≤ (((B : ℝ) + 2) / (Y + 1)) ^ 2 * hitMass B := by
  have hb : 0 ≤ (B : ℝ) := by exact_mod_cast hB
  have hy : 0 ≤ (Y : ℝ) := by exact_mod_cast hY
  rw [hit_formula hB, hit_formula hY]
  field_simp
  linarith

theorem survival_gate (Q : ℤ → Forest → Prop)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hL : 0 ≤ L) (hY : 0 ≤ Y)
    (hQ : ∀ y : ℤ, L < y → y ≤ Y → ∀ n,
      restrictedTotal (Q y) n ≤ 2 - 12 * p / (y : ℝ) ^ 2)
    (hB : L ≤ B) (hx : B ≤ x) (n : ℕ) :
    survivingMass Q L n x ≤ gateLoss p L B Y * hitMass x := by
  have hb := hL.trans hB
  apply surviving_above Q hL hB (gateLoss_nonneg p hL hb Y) _ n hx
  intro m
  refine (truncated_barrier Q hp hp' hL hY hQ m hb).trans ?_
  rw [gateLoss, add_mul]
  refine add_le_add ?_ (hit_ratio hb hY)
  rw [barrier, spineFactor, spineFactor, Real.rpow_neg (by positivity),
    Real.rpow_neg (by positivity), Real.div_rpow (by positivity) (by positivity)]
  exact le_of_eq (by simp only [div_eq_mul_inv, inv_inv]; ring)

theorem window_gate (S : ∀ n, Finset (PlaneLabelledTree n)) (C : Finset ℕ)
    (Q : ℤ → Forest → Prop) (hp : 0 ≤ p) (hp' : p ≤ 1) (hL : 0 ≤ L) (hY : 0 ≤ Y)
    (hQ : ∀ y : ℤ, L < y → y ≤ Y → ∀ n,
      restrictedTotal (Q y) n ≤ 2 - 12 * p / (y : ℝ) ^ 2)
    (hB : L ≤ B) (hx : B ≤ x)
    (hS : ∀ m ∈ C, ∀ t ∈ S m, survives Q L (originalPlaneSpatialTree t) x) :
    ∑ m ∈ C, sizeMass m * treeFrequency (S m) ≤ gateLoss p L B Y * hitMass x := by
  rw [tree_window S C (fun t => survives Q L t x) hS]
  let F := (C.sigma S).image originalForest
  let n := F.sup BinaryTree.numNodes + 1
  have h : F ⊆ trees n := by
    intro t ht
    exact mem_trees (Nat.lt_succ_of_le (Finset.le_sup (f := BinaryTree.numNodes) ht))
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg h (fun t _ _ => marked_nonneg _ t)) ?_
  exact survival_gate Q hp hp' hL hY hQ hB hx n

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann
