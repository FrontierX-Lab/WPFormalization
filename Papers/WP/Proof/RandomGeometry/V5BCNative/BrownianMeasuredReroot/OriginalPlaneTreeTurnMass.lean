import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeTurnLabel
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeSpineDepth
import Batteries.Tactic.OpenPrivate

/-! At the last ancestor at height twice d, the outgoing edge drops
one unit. The remaining forest contains the original starting point.
The two estimates multiply under the critical weights. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width

open private pairTree pairTree_inj from
  Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeSpineEvent

def forkEvent (d b : ℤ) : Forest → Prop
  | .nil => False
  | .node i l r => i = 0 ∧
    0 < tally (2 * d) (fun t => floorLabel t b ≤ 0) l (2 * d - 1) 0 ∧ d ≤ roof r 0

variable {d b : ℤ}

private theorem fork_edge (d b : ℤ) (i : Fin 3) (l r : Forest) :
    markedMass (forkEvent d b) (.node i l r) ≤
      treeWeight l * tally (2 * d) (fun t => floorLabel t b ≤ 0) l (2 * d - 1) 0 *
        markedMass (fun t => d ≤ roof t 0) r / 12 := by
  classical
  by_cases h : forkEvent d b (.node i l r)
  · rw [markedMass, ite_eq_left h, node_weight, markedMass, ite_eq_left h.2.2]
    have h₀ : (1 : ℝ) ≤ tally (2 * d) (fun t => floorLabel t b ≤ 0) l (2 * d - 1) 0 :=
      by exact_mod_cast h.2.1
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right (treeWeight_pos l).le h₀) (treeWeight_pos _).le) (by norm_num)
  rw [markedMass, ite_eq_right h]
  exact div_nonneg (mul_nonneg (mul_nonneg (treeWeight_pos _).le (Nat.cast_nonneg _))
    (marked_nonneg _ _)) (by norm_num)

theorem fork_decompose (n : ℕ) (d b : ℤ) :
    restrictedTotal (forkEvent d b) (n + 1) ≤
      loadAt (2 * d) (fun t => floorLabel t b ≤ 0) n (2 * d - 1) 0 *
      restrictedTotal (fun t => d ≤ roof t 0) n / 4 := by
  have hn : (BinaryTree.nil : Forest) ∉ (Finset.univ ×ˢ trees n ×ˢ trees n).image pairTree := by
    simp [pairTree]
  have he : trees (n + 1) =
      insert BinaryTree.nil ((Finset.univ ×ˢ trees n ×ˢ trees n).image pairTree) := rfl
  have hz : markedMass (forkEvent d b) .nil = 0 := by simp [markedMass, forkEvent]
  rw [restrictedTotal, he, Finset.sum_insert hn, Finset.sum_image pairTree_inj.injOn, hz,
    zero_add, Finset.sum_product]
  simp only [Finset.sum_product]
  refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun l _ =>
    Finset.sum_le_sum fun r _ => fork_edge d b i l r).trans ?_
  simp only [← Finset.sum_div, ← Finset.mul_sum, ← Finset.sum_mul, loadAt, restrictedTotal,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  exact le_of_eq (by ring)

def forkPrice (d b : ℤ) : ℝ :=
  steepConstant * hitMass b * steep d / d * hitMass d / 4

theorem fork_mass (hd : 0 < d) (b : ℤ) (F : Finset Forest) :
    ∑ t ∈ F, markedMass (forkEvent d b) t ≤ forkPrice d b := by
  let n := F.sup BinaryTree.numNodes
  have ht : F ⊆ trees (n + 1) := fun _ ht =>
    mem_trees (Nat.lt_succ_of_le (Finset.le_sup (f := BinaryTree.numNodes) ht))
  refine (Finset.sum_le_sum_of_subset_of_nonneg ht (fun _ _ _ => marked_nonneg _ _)).trans
    ((fork_decompose n d b).trans ?_)
  have hh := loadAt_entrance (hit_nonneg b) (restricted_hit b) hd n
  exact div_le_div_of_nonneg_right (mul_le_mul hh (roof_bound d (trees n))
    (restricted_nonneg _ _) ((loadAt_nonneg _ _ _ _ _).trans hh)) (by norm_num)

theorem someTurn_fork (hd : 0 < d) (b : ℤ) (L : ℕ) (F : Finset Forest) :
    ∑ t ∈ F, markedMass (someTurn (forkEvent d b) L) t ≤ L * forkPrice d b :=
  turn_bound (fork_mass hd b) L F

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width
