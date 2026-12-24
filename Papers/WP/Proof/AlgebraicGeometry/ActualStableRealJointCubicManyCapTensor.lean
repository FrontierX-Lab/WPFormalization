import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicHighCapGrid
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicManyCapCorners

/-! Each compact corner contributes one negative sign to the sampled box. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.ManyCap

open WP.External Cutting WP.V5.GenuineChildCut WP.Analysis.DifferentialPolynomials
open Physical Physical.Weak Drop.MeasuredCut Filter MeasureTheory Set Function
open scoped _root_.Topology

open JointCap

variable {d m n g : ℕ}

open HighCap

theorem sample_succ (k : Fin (m + 1) → ℕ) (f : (Fin (m + 1) → Fin (d + 1)) → ℝ) :
    sample d k f = ∑ a : Fin (d+1), HighCap.signed (k 0) a * sample d (fun i : Fin m => k i.succ)
      (fun j => f (Fin.cons (α := fun _ => Fin (d+1)) a j)) := by
  unfold sample
  rw [← (Fin.consEquiv (fun _ : Fin (m + 1) => Fin (d+1))).sum_comp
    (fun j => (∏ i, HighCap.signed (k i) (j i)) * f j),Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fin.prod_univ_succ,mul_assoc]
  simp only [Fin.consEquiv_apply,Fin.cons_zero,Fin.cons_succ]
  rfl

theorem signed_zero (k : ℕ) : (∑ a : Fin (d + 1), HighCap.signed k a) = 0 := by
  simp only [HighCap.signed,← Finset.mul_sum]
  have h := fixed_monomial (k + 1) (Nat.zero_le d)
  simp only [pow_zero,mul_one,Nat.zero_ne_add_one,ite_false] at h
  rw [h,mul_zero]

def radii (j : Fin m → Fin (d + 1)) (i : Fin m) : ℝ := radius (j i)

theorem sample_corners (k : Fin m → ℕ) (f : (Fin m → ℝ) → ℝ) :
    sample d k (fun j => corners (radii j) f) =
      (-1 : ℝ) ^ m * sample d k (fun j => f (fun i => node (j i))) := by
  induction m with
  | zero =>
    rw [pow_zero,one_mul]
    exact congrArg (sample d k) (funext fun j => congrArg f (Subsingleton.elim _ _))
  | succ m ih =>
    let k' : Fin m → ℕ := fun i => k i.succ
    let f' (r : ℝ) (v : Fin m → ℝ) := f (Fin.cons (α := fun _ => ℝ) r v)
    let val (r : ℝ) := sample d k' (fun j => f' r (fun i => node (j i)))
    have h (a : Fin (d+1)) :
        sample d (fun i : Fin m => k i.succ) (fun j => corners
          (radii (Fin.cons (α := fun _ => Fin (d+1)) a j)) f) =
        (-1 : ℝ)^m * (val 0 - val (node a)) := by
      have he := radius_sq a
      have ht (j : Fin m → Fin (d+1)) :
          tail (radii (Fin.cons (α := fun _ => Fin (d+1)) a j)) = radii j := by
        funext i
        simp only [tail,radii,Fin.cons_succ]
      simp only [corners,ht]
      simp only [radii,Fin.cons_zero,he]
      refine (ih k' (fun z => f' 0 z - f' (node a) z)).trans ?_
      simp only [val,sample,mul_sub,Finset.sum_sub_distrib]
    rw [sample_succ,sample_succ]
    have h' (a : Fin (d+1)) :
        (fun j : Fin m → Fin (d+1) => f (fun i =>
          node (Fin.cons (α := fun _ => Fin (d+1)) a j i))) =
          fun j => f' (node a) (fun i => node (j i)) := by
      funext j
      apply congrArg f
      funext i
      refine Fin.cases ?_ (fun l => ?_) i <;> simp
    simp_rw [h',h]
    change (∑ a : Fin (d+1), HighCap.signed (k 0) a * ((-1 : ℝ)^m * (val 0 - val (node a)))) =
      (-1 : ℝ)^(m + 1) * ∑ a : Fin (d+1), HighCap.signed (k 0) a * val (node a)
    simp_rw [mul_left_comm (HighCap.signed (k 0) _) ((-1 : ℝ) ^ m), ← Finset.mul_sum]
    simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,signed_zero,zero_mul]
    rw [pow_succ]
    ring

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.ManyCap
