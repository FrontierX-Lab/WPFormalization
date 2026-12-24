import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicHighCapProbe

/-! Factor the simultaneous sample at its first node and insert the remaining nodes. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic

open Physical Physical.Weak Filter HighCap
open scoped _root_.Topology

variable {m d : ℕ}

theorem many_sample_succ (k : Fin (m + 1) → ℕ) (f : (Fin (m + 1) → Fin (d + 1)) → ℝ) :
    sample d k f = ∑ j : Fin (d + 1), HighCap.signed (k 0) j *
      sample d (fun i : Fin m => k i.succ) (fun w => f (Fin.cons j w)) := by
  rw [sample,← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (m + 1) => Fin (d + 1))),
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [sample,Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  simp only [Fin.consEquiv_apply,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,mul_assoc]
  rfl

theorem many_cons_node (j : Fin (d + 1)) (w : Fin m → Fin (d + 1)) :
    (fun i : Fin (m + 1) => node ((Fin.cons j w : Fin (m + 1) → Fin (d + 1)) i)) =
      Fin.cons (node j) (fun i => node (w i)) := by
  funext i
  cases i using Fin.cases <;> simp

theorem many_cons_add (x a : ℝ) (z : Fin m → ℝ) (i : Fin m) :
    (Fin.cons x z : Fin (m + 1) → ℝ) + Pi.single i.succ a =
      Fin.cons x (z + Pi.single i a) := by
  funext j
  cases j using Fin.cases <;> simp [Pi.single_apply]

theorem many_cons_single (x : ℝ) :
    (Pi.single 0 x : Fin (m + 1) → ℝ) = Fin.cons x (0 : Fin m → ℝ) := by
  funext j
  cases j using Fin.cases <;> simp

theorem many_cons_zero :
    (Fin.cons 0 (0 : Fin m → ℕ) : Fin (m + 1) → ℕ) = 0 := by
  funext j
  cases j using Fin.cases <;> simp

theorem many_first_update (k : Fin (m + 1) → ℕ) :
    Function.update (fun i => k i + 1) 0 0 =
      Fin.cons 0 (fun i : Fin m => k i.succ + 1) := by
  funext j
  cases j using Fin.cases <;> simp

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic
