import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeTurnBound

/-! Inverting all edge labels is weight preserving. It turns the
upper excursion of the complementary branch into a first passage. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width

def invertSteps : Forest → Forest
  | .nil => .nil
  | .node i l r => .node (backStep i) (invertSteps l) (invertSteps r)

theorem invertSteps_involutive : Function.Involutive invertSteps := by
  intro t
  induction t with
  | nil => rfl
  | node i l r hl hr => rw [invertSteps, invertSteps, backStep_back, hl, hr]

theorem invertSteps_size (t : Forest) : (invertSteps t).numNodes = t.numNodes := by
  induction t with
  | nil => rfl
  | node i l r hl hr => rw [invertSteps, BinaryTree.numNodes, BinaryTree.numNodes, hl, hr]

def roof (t : Forest) (x : ℤ) := -floorLabel (invertSteps t) (-x)

theorem roof_node (i : Fin 3) (l r : Forest) (x : ℤ) :
    roof (.node i l r) x = max (roof l (offspring x i)) (roof r x) := by
  have he : offspring (-x) (backStep i) = -offspring x i := by
    simp only [offspring, backStep]
    omega
  simp only [roof, invertSteps, floorLabel, he]
  omega

theorem roof_root (t : Forest) (x : ℤ) : x ≤ roof t x := by
  induction t with
  | nil => simp [roof, invertSteps, floorLabel]
  | node i l r _ hr => exact hr.trans ((le_max_right _ _).trans_eq (roof_node i l r x).symm)

theorem roof_concat (u v : Forest) (x : ℤ) :
    roof (concatRoot u v) x = max (roof u x) (roof v x) := by
  induction u with
  | nil =>
    have hh : roof .nil x = x := by simp [roof, invertSteps, floorLabel]
    rw [concatRoot, hh, max_eq_right (roof_root v x)]
  | node i l r _ ih => rw [concatRoot, roof_node, roof_node, ih, max_assoc]

theorem roof_shift (t : Forest) (x d : ℤ) : roof t (x + d) = roof t x + d := by
  unfold roof
  rw [neg_add, floor_shift]
  omega

theorem roof_bound (d : ℤ) (F : Finset Forest) :
    ∑ t ∈ F, markedMass (fun u => d ≤ roof u 0) t ≤ hitMass d := by
  classical
  have h := hit_mass d
  have h₀ (t : Forest) :
      markedMass (fun u => d ≤ roof u 0) t =
        if floorLabel (invertSteps t) d ≤ 0 then treeWeight (invertSteps t) else 0 := by
    have hh := floor_shift (invertSteps t) 0 d
    rw [zero_add] at hh
    have he : d ≤ roof t 0 ↔ floorLabel (invertSteps t) d ≤ 0 := by
      unfold roof
      rw [neg_zero, hh]
      omega
    simp only [markedMass, he, treeWeight, invertSteps_size]
  rw [Finset.sum_congr rfl (fun t _ => h₀ t), ← Finset.sum_image
    (f := fun t => if floorLabel t d ≤ 0 then treeWeight t else 0)
    invertSteps_involutive.injective.injOn, ← h.tsum_eq]
  refine h.summable.sum_le_tsum _ fun t _ => ?_
  split
  · exact (treeWeight_pos t).le
  exact le_rfl

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width
