import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutOddPartition
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutThetaTwin
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutFiniteLaw

/-! The two integration kernels preserve finite odd expansions after weighting. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open WP.External MeasureTheory WP.V5.GenuineChildCut
open Leading

namespace Cutting

variable {g n : ℕ} {f k : List ℝ → ℝ}

theorem OddPolynomial.both (hf : OddPolynomial n f) (u v : ℕ) :
    OddPolynomial (n+1) (fun L => L.head! * (f L.tail * Moments.both u v L.head!)) := by
  refine (odd_sum (Finset.range (u+v+3)) (fun l L =>
    kernelWeight l * (D (u+v+2-l) L.head! * f L.tail))
    (fun l _ => (hf.cons _).scale _)).congr ?_
  intro L _
  rw [mul_left_comm L.head!, Moments.both_kernel, Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => by ring

theorem odd_single {j : ℕ} (hj : j < n) (u : ℕ) {d : List ℕ} (hd : d.length = n - 1) :
    OddPolynomial (n+1) (fun L => L.head! * (L.tail[j]! *
      (block d (L.tail.eraseIdx j) * Moments.single u L.head! L.tail[j]!))) := by
  let F (l i : ℕ) (L : List ℝ) := (kernelWeight l * (2 * (i : ℝ) + 1)) *
    (D (u+1-l-i) L.head! * (D i L.tail[j]! * block d (L.tail.eraseIdx j)))
  have he (l i : ℕ) : OddPolynomial (n+1) (F l i) :=
    ((odd_erase hj i hd).cons _).scale _
  refine (odd_sum (Finset.range (u+2)) (fun l L =>
    ∑ i ∈ Finset.range (u+1-l+1), F l i L)
    (fun l _ => odd_sum _ (F l) (fun i _ => he _ _))).congr ?_
  intro L _
  rw [mul_left_comm L.tail[j]!, mul_left_comm L.head!, Moments.single_kernel, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Moments.twin_sum, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by unfold F; ring

end Cutting
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
