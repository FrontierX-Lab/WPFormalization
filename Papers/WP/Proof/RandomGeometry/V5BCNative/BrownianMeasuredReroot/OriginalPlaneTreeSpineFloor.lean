import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeSpineMass

/-! Exact first passage probabilities under the critical finite-tree law. -/

noncomputable section
set_option autoImplicit false
open Filter
open scoped Topology
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann

def treeWeight (t : Forest) : ℝ := 1 / (12 : ℝ) ^ t.numNodes

theorem treeWeight_pos (t : Forest) : 0 < treeWeight t := by unfold treeWeight; positivity

theorem node_weight (i : Fin 3) (l r : Forest) :
    treeWeight (.node i l r) = treeWeight l * treeWeight r / 12 := by
  simp only [treeWeight, BinaryTree.numNodes, pow_succ, pow_add]
  ring

theorem treeWeight_sum : HasSum treeWeight 2 := by
  have h (t : Forest) (x : ℤ) : mass (fun _ => 1) t x = treeWeight t := by
    induction t generalizing x with
    | nil => simp [mass, treeWeight]
    | node i l r hl hr => rw [mass, hl, hr, node_weight]
  exact (critical_sum (fun _ => 1) (fun _ => 2) (fun _ => zero_le_one)
    (fun _ => by norm_num) (fun _ => by norm_num) 0).congr_fun (fun t => (h t 0).symm)

theorem floor_mass (x : ℤ) :
    HasSum (fun t => if 0 < floorLabel t x then treeWeight t else 0) (base (x - 1)) := by
  have h (t : Forest) (y : ℤ) :
      mass atom t y = if 0 ≤ floorLabel t y then treeWeight t else 0 := by
    induction t generalizing y with
    | nil => simp [mass, atom, treeWeight, floorLabel]
    | node i l r hl hr =>
      rw [mass, hl, hr, node_weight, floorLabel]
      split_ifs <;> first | omega | simp
  refine (critical_sum atom base (fun x => by unfold atom; split <;> norm_num)
    (fun y => ⟨base_nonneg y, (cap_bounds y).1.trans (cap_bounds y).2⟩)
    base_recursion (x - 1)).congr_fun (fun t => ?_)
  rw [h, sub_eq_add_neg, floor_shift]
  split_ifs <;> first | rfl | omega

def hitMass (x : ℤ) := 2 - base (x - 1)

theorem hit_mass (x : ℤ) :
    HasSum (fun t => if floorLabel t x ≤ 0 then treeWeight t else 0) (hitMass x) := by
  refine (treeWeight_sum.sub (floor_mass x)).congr_fun ?_
  intro t
  split_ifs <;> first | omega | simp

theorem hit_formula {x : ℤ} (hx : 0 ≤ x) :
    hitMass x = 4 / (((x : ℝ) + 1) * (x + 2)) := by
  by_cases hx' : 0 ≤ x - 1
  · rw [hitMass, base, ite_eq_left hx', sub_sub_cancel]
    push_cast
    congr 1
    ring
  · have he : x = 0 := by omega
    norm_num [he, hitMass, base]

theorem hit_nonneg (x : ℤ) : 0 ≤ hitMass x :=
  sub_nonneg.mpr ((cap_bounds _).1.trans (cap_bounds _).2)

theorem depth_mass {x r : ℤ} (h : 0 ≤ x + r) :
    HasSum (fun t => if floorLabel t x ≤ -r then treeWeight t / 2 else 0)
      (2 / (((x + r : ℤ) : ℝ) + 1) / (((x + r : ℤ) : ℝ) + 2)) := by
  have ht := (hit_mass (x + r)).div_const 2
  rw [hit_formula h, show 4 / ((((x + r : ℤ) : ℝ) + 1) * (((x + r : ℤ) : ℝ) + 2)) / 2 =
      2 / (((x + r : ℤ) : ℝ) + 1) / (((x + r : ℤ) : ℝ) + 2) by
        simp only [div_eq_mul_inv, mul_inv_rev]; ring] at ht
  refine ht.congr_fun fun t => ?_
  rw [floor_shift]
  split_ifs <;> first | rfl | omega | simp

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann
