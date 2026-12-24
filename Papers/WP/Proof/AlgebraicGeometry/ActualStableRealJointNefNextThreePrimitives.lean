import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextValidTwo
import Papers.WP.Proof.Intersection.IZKdVRecurrence

/-! The eleven primitive values needed by the genus-three projection. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open Progression

open WP.External
variable (P : PsiTheory)

theorem three_primitives :
    P.psi 3 [7] = 1/82944 ∧
    P.psi 3 [2,6] = 77/414720 ∧
    P.psi 3 [3,5] = 503/1451520 ∧
    P.psi 3 [4,4] = 607/1451520 ∧
    P.psi 3 [2,2,5] = 17/5760 ∧
    P.psi 3 [2,3,4] = 1121/241920 ∧
    P.psi 3 [3,3,3] = 583/96768 ∧
    P.psi 3 [2,2,2,4] = 53/1152 ∧ P.psi 3 [2,2,3,3] = 205/3456 ∧
    P.psi 3 [2,2,2,2,3] = 193/288 ∧ P.psi 3 [2,2,2,2,2,2] = 1225/144 := by
  have t := WP.one_point P 3 (by decide)
  norm_num [pure,Nat.factorial] at t
  have a := tau_two P 3 (by decide)
  have b := tau_three P 3 (by decide)
  have c := tau_four P 3 (by decide)
  have d := tau_two_two P 3 (by decide)
  have e := tau_two_three P 3 le_rfl
  have f := tau_two_two_two P 3 le_rfl
  norm_num [t] at a b c d e f
  have h32 : P.psi 2 [3,2] = P.psi 2 [2,3] := P.symmetry 2 _ _ (by decide)
  have h231 : P.psi 2 [2,3,1] = P.psi 2 [1,2,3] := P.symmetry 2 _ _ (by decide)
  have h2221 : P.psi 2 [2,2,2,1] = P.psi 2 [1,2,2,2] := P.symmetry 2 _ _ (by decide)
  have h53 : P.psi 3 [5,3] = P.psi 3 [3,5] := P.symmetry 3 _ _ (by decide)
  have h243 : P.psi 3 [2,4,3] = P.psi 3 [2,3,4] := P.symmetry 3 _ _ (by decide)
  have hs : P.psi 2 [0,1,3,3] = P.psi 2 [1,0,3,3] := P.symmetry 2 _ _ (by decide)
  have hd (l : List ℤ) := P.dilaton 2 l (by unfold Stable; omega)
  have h₃ := three_three P 3 3 (by decide)
  have h₄ := two_two_three P 3 3 (by decide)
  have h₅ := four_twos P 3 3 (by decide)
  norm_num [double_two_three,double_three_twos,single_two_two,single_three P (g := 2)
    (by decide),hs,h32,h231,h2221,h53,h243,b,e,f,hd,psi_2_2_3,psi_2_2_2_2] at h₃ h₄ h₅
  have h₆ := izIntersectionCoefficient_recursion P 3 (by decide)
  rw [show Finset.Icc 1 (3 - 1) = ({1,2} : Finset ℕ) by decide] at h₆
  have h' := izIntersectionCoefficient_recursion P 2 (by decide)
  norm_num [izIntersectionCoefficient_one] at h'
  norm_num [izIntersectionCoefficient_one,h',izIntersectionCoefficient_eq_pure P 3 (by decide),
    pure,List.replicate_succ,Nat.factorial] at h₆
  exact ⟨t,a,b,c,d,e,by linarith only [h₃],f,by linarith only [h₃,h₄],
    by linarith only [h₃,h₄,h₅],by linarith only [h₆]⟩

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
