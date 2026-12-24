import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointQuinticSolve
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicOneGap
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextFourLeading
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointMixedNormalized
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointMixedLowering

/-! The first moving-point moments over the unmarked genus-three atlas. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Quintic

open WP.External WP.External.TopPairing OnePointTop
open OnePointTop.Progression
open WP.Analysis.DifferentialPolynomials

private theorem stable₃ : WP.Stable 3 0 := by decide
private theorem stable₁ : WP.Stable 3 1 := by decide

private def moment (k : ℕ) := KMZ.normalized [k] stable₁ (7-k)

private theorem read (P : PsiTheory) (k : ℕ) (hk : k ≤ 7) :
    moment k = kappaPsiSum P 3 [k] + mixedGap P 3 [k] (7-k) := by
  let d : Fin 1 → ℕ := fun _ => k
  have he : List.ofFn d = [k] := by simp [d,List.ofFn_succ]
  have ht := geometric_kappa_transform 3 1 d stable₁ (by simpa [d,dimension] using hk)
  rw [normalized_of_list stable₁ d _ he stable₁,he] at ht
  simp only [d,Fin.sum_univ_one,show WP.dimension 3 1 = 7 by decide] at ht
  rw [moment,ht,← show deficit 3 [k] = 7-k by simp [deficit,dimension],← Cubic.raw_gap]
  ring

private theorem model (P : PsiTheory) :
    kappaPsiSum P 3 [1] = 8497697 / 298598400 ∧
    kappaPsiSum P 3 [2] = 8983379 / 348364800 ∧
    kappaPsiSum P 3 [3] = 127189 / 8709120 ∧
    kappaPsiSum P 3 [4] = 47209 / 8709120 ∧
    kappaPsiSum P 3 [5] = 3781 / 2903040 ∧
    kappaPsiSum P 3 [6] = 77 / 414720 ∧
    kappaPsiSum P 3 [7] = 1 / 82944 := by
  obtain ⟨_,a,b,c,d,e,f,g,_⟩ := low_q_three P
  have hd (i : ℕ) (hi : i ≤ 7) :
      q P 3 i = (Real.pi ^ 2 / 2) ^ (7-i) *
        ((oddFactorial i : ℝ) * kappaPsiSum P 3 [i]) := by
    rw [q,normalized_kappa_zero P 3 [i] stable₁ (by simpa [dimension] using hi)]
    simp [deficit,dimension]
  have hp := Real.pi_pos
  rw [hd 1 (by decide)] at a
  rw [hd 2 (by decide)] at b
  rw [hd 3 (by decide)] at c
  rw [hd 4 (by decide)] at d
  rw [hd 5 (by decide)] at e
  rw [hd 6 (by decide)] at f
  rw [hd 7 (by decide)] at g
  norm_num [oddFactorial,Finset.prod_range_succ] at a b c d e f g
  field_simp at a b c d e f g
  constructor
  · linarith only [a]
  constructor
  · linarith only [b]
  constructor
  · linarith only [c]
  constructor
  · linarith only [d]
  constructor
  · linarith only [e]
  constructor
  · linarith only [f]
  · linarith only [g]

private theorem moments :
    moment 1 = 8497697 / 298598400 - weightedResidual / 144 ∧
    moment 2 = 8983379 / 348364800 - weightedResidual / 24 ∧
    moment 3 = 127189 / 8709120 - weightedResidual / 8 ∧
    moment 4 = 47209 / 8709120 - weightedResidual / 6 ∧
    moment 5 = 3781 / 2903040 ∧
    moment 6 = 77 / 414720 ∧
    moment 7 = 1 / 82944 := by
  let P := topologicalPsiTheory
  have hz : mixedGap P 3 [4,4] 0 = weightedResidual := by
    simpa [mixedGap,KMZ.mass,backgrounds_zero,backgroundDegrees,signed] using defect_eq P
  obtain ⟨a,b,c,d,e,f,g⟩ := model P
  norm_num [read P 1 (by decide),read P 2 (by decide),read P 3 (by decide),
    read P 4 (by decide),read P 5 (by decide),read P 6 (by decide),read P 7 (by decide),
    Cubic.mixed1,Cubic.mixed2,Cubic.mixed3,Cubic.mixed4,Cubic.mixed5,Cubic.mixed6,Cubic.mixed7,
    a,b,c,d,e,f,g,hz,sub_eq_add_neg,neg_div]

/-- Pull the unmarked logarithmic class back to the moving point family. -/
theorem first_moments :
    actualPull stable₃ 1 6 0 = 176557 / 26880 ∧
    actualPull stable₃ 2 5 0 = 176557 / 107520 ∧
    actualPull stable₃ 3 4 0 = 75899 / 322560 + weightedResidual := by
  obtain ⟨a,b,c,d,e,f,g⟩ := moments
  simp only [moment,Nat.reduceSub] at a b c d e f g
  have e₁ := normalized_difference [] stable₃ 6 1
  have e₂ := normalized_difference [] stable₃ 5 2
  have e₃ := normalized_difference [] stable₃ 4 3
  norm_num [Fin.sum_univ_succ,insertionCoeff,Nat.factorial] at e₁ e₂ e₃
  have hv : (fun i : Fin ([] : List ℕ).length => ([] : List ℕ)[i.val]) = 0 := by
    funext i
    exact Fin.elim0 i
  rw [hv] at e₁ e₂ e₃
  constructor
  · linarith only [a,b,c,d,e,f,g,e₁]
  constructor
  · linarith only [b,c,d,e,f,g,e₂]
  · linarith only [c,d,e,f,g,e₃]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Quintic
