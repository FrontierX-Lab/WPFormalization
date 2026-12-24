import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutKappa
import Papers.WP.Proof.Intersection.PositiveKernelPolynomial

/-! The physical kernel weights and the signed child coefficient operator. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open WP.External MeasureTheory WP.V5.GenuineChildCut
open Leading

namespace Cutting


def kernelWeight (l : ℕ) : ℝ := 4 ^ l * WP.theta 0 l

theorem kernelWeight_zero : kernelWeight 0 = 1 := by
  rw [kernelWeight,pow_zero,one_mul,WP.Analysis.theta_zero_closed 0 ⟨le_rfl,WP.y₀_pos.le⟩]

theorem kernelWeight_pos (l : ℕ) : 0 < kernelWeight l :=
  mul_pos (by positivity)
    (zero_lt_one.trans_le (WP.piTheta_ge_one _ ⟨le_rfl,WP.y₀_pos.le⟩ l))

theorem kernelWeight_inverse (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), kernelWeight j *
        (4 ^ (n - j) * WP.realCoeff (WP.barK 0) (n - j)) = if n = 0 then 1 else 0 := by
  have h := WP.theta_kernel_convolution 0 ⟨le_rfl,WP.y₀_pos.le⟩ n
  refine Eq.trans (b := 4 ^ n *
    ∑ j ∈ Finset.range (n + 1), WP.theta 0 j * WP.realCoeff (WP.barK 0) (n - j)) ?_ ?_
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have he := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    rw [kernelWeight,mul_mul_mul_comm,← pow_add,Nat.add_sub_of_le he]
  rw [h]
  split
  next hn => simp [hn]
  exact mul_zero _

def entry (g : ℕ) (d : List ℤ) : ℝ :=
  if ∀ k ∈ d, 0 ≤ k then coeff g (d.map Int.toNat).get else 0

theorem entry_nat (g : ℕ) (d : List ℕ) : entry g (d.map Int.ofNat) = coeff g d.get := by
  have he : (d.map Int.ofNat).map Int.toNat = d := by simp [Function.comp_def]
  rw [entry,ite_eq_left (by simp),he]

def coeffChildren (g p : ℕ) (d : List ℤ) : ℝ :=
  (∑ j ∈ Finset.range d.length, (2 * (d[j]! : ℝ) + 1) *
    entry g (((p : ℤ) + d[j]! - 1) :: d.eraseIdx j)) +
  (if g = 0 then 0 else (1/2 : ℝ) * ∑ u ∈ Finset.range (p - 1),
    entry (g - 1) ((u : ℤ) :: ((p : ℤ) - 2 - u) :: d)) +
  (1/2 : ℝ) * ∑ u ∈ Finset.range (p - 1), ∑ k ∈ Finset.range (g + 1),
    ∑ I ∈ (Finset.range d.length).powerset,
      entry k ((u : ℤ) :: WP.selected d I) *
      entry (g - k) (((p : ℤ) - 2 - u) :: WP.selected d ((Finset.range d.length) \ I))

end Cutting
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
