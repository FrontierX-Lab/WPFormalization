import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutSignedScale

/-! The three cuts all preserve the signed deficit, additively on a split. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open WP.External MeasureTheory WP.V5.GenuineChildCut
open Leading

namespace Cutting

open WP.PositiveConvolution

variable {g : ℕ} {P : WP.PsiTheory}

theorem merged_deficit (g p : ℕ) (d : List ℤ) (j : ℕ) (hj : j < d.length) :
    signedDeficit g (((p : ℤ) + d[j]! - 1) :: d.eraseIdx j) =
      signedDeficit g ((p : ℤ) :: d) := by
  have e : d[j]! + (d.eraseIdx j).sum = d.sum := by
    simp [hj]
  simp only [signedDeficit,List.length_cons,List.length_eraseIdx_of_lt hj,List.sum_cons]
  omega

theorem handle_deficit (g p : ℕ) (d : List ℤ) (u : ℕ) (hg : g ≠ 0) :
    signedDeficit (g - 1) ((u : ℤ) :: ((p : ℤ) - 2 - u) :: d) =
      signedDeficit g ((p : ℤ) :: d) := by
  simp only [signedDeficit,List.length_cons,List.sum_cons]
  omega

theorem split_deficit (g p : ℕ) (d : List ℤ) (u k : ℕ) (I : Finset ℕ) (hk : k ≤ g) :
    signedDeficit k ((u : ℤ) :: WP.selected d I) +
      signedDeficit (g - k) (((p : ℤ) - 2 - u) :: WP.selected d ((Finset.range d.length) \ I)) =
        signedDeficit g ((p : ℤ) :: d) := by
  have e := WP.selected_partition_sum d I
  have f := WP.selected_partition_length d I
  simp only [signedDeficit,List.length_cons,List.sum_cons]
  omega

theorem children_scale (h : Scaled g P) (p : ℕ) (d : List ℤ) :
    coeffChildren g p d =
      (4 : ℝ) ^ signedDeficit g ((p : ℤ) :: d) * WP.normalizedChildren P g p d 0 := by
  let z := (4 : ℝ) ^ signedDeficit g ((p : ℤ) :: d)
  rw [coeffChildren,WP.normalizedChildren,mul_add z,mul_add z]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [signed_scale h le_rfl,merged_deficit g p d j (Finset.mem_range.mp hj),mul_left_comm]
    rfl
  · by_cases hg : g = 0
    · simp [hg]
    rw [ite_eq_right hg,ite_eq_right hg,mul_left_comm z]
    apply congrArg (fun t : ℝ => 1 / 2 * t)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [signed_scale h (Nat.sub_le g 1),handle_deficit g p d u hg]
    rfl
  rw [mul_left_comm z]
  apply congrArg (fun t : ℝ => 1 / 2 * t)
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun k hk =>
    Finset.sum_congr rfl fun I _ => ?_
  have hkg := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  rw [signed_scale h hkg,signed_scale h (Nat.sub_le g k),mul_mul_mul_comm,
    ← zpow_add₀ (show (4 : ℝ) ≠ 0 by norm_num),split_deficit g p d u k I hkg]
  rfl

end Cutting
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
