import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointSlopeMixed
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointQuinticMixedPivot

/-! Only mixed genus-five lists are needed to recover the genus-three pivot. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Quintic

open Descendant Universal WP.Analysis.DifferentialPolynomials

/-- The ten original tests not supplied by the separated-exponent rows at genus five. -/
def Ten : Prop :=
  residual [6,5,5] = 0 ∧
  residual [8,6,2] = 0 ∧
  residual [7,6,2,2] = 0 ∧
  residual [6,5,4,2] = 0 ∧
  residual [5,4,4,4] = 0 ∧
  residual [7,5,2,2,2] = 0 ∧
  residual [5,4,4,3,2] = 0 ∧
  residual [5,4,3,3,3] = 0 ∧
  residual [6,4,4,2,2] = 0 ∧
  residual [4,3,3,3,3,3] = 0

def Seed : Prop := Slope.MixedTests 5 ∧ Ten

theorem ten_of_tests (h : Slope.Tests 5) : Ten := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact at_five h 5 [5,5] (by decide) (by norm_num) (by norm_num) (by norm_num)
  · exact at_five h 7 [6,2] (by decide) (by norm_num) (by norm_num) (by norm_num)
  · exact at_five h 6 [6,2,2] (by decide) (by norm_num) (by norm_num) (by norm_num)
  · exact at_five h 5 [5,4,2] (by decide) (by norm_num) (by norm_num) (by norm_num)
  · exact at_five h 4 [4,4,4] (by decide) (by norm_num) (by norm_num) (by norm_num)
  · exact at_five h 6 [5,2,2,2] (by decide) (by norm_num) (by norm_num) (by norm_num)
  · exact at_five h 4 [4,4,3,2] (by decide) (by norm_num) (by norm_num) (by norm_num)
  · exact at_five h 4 [4,3,3,3] (by decide) (by norm_num) (by norm_num) (by norm_num)
  · exact at_five h 5 [4,4,2,2] (by decide) (by norm_num) (by norm_num) (by norm_num)
  · exact at_five h 3 [3,3,3,3,3] (by decide) (by norm_num) (by norm_num) (by norm_num)

private theorem separated (h : Seed) (m : ℤ) (d : List ℤ)
    (hm : 2 ≤ m) (hd : ∀ i ∈ d, 2 ≤ i ∧ i ≤ m)
    (ht : (m :: d).sum = 3 * (5 : ℤ) - 3 + (m :: d).length)
    (hr : ∃ i ∈ d, 3 ≤ i ∧ i + 2 ≤ m) : residual ((m+1) :: d) = 0 := by
  have a := h.1 m d hm hd ht hr
  simpa [residual,sub_eq_zero] using a

theorem short_mixed (h : Seed) :
    residual [6,5,5] = 0 ∧
    residual [7,5,4] = 0 ∧
    residual [7,6,3] = 0 ∧
    residual [8,4,4] = 0 ∧
    residual [8,5,3] = 0 ∧
    residual [8,6,2] = 0 ∧
    residual [9,4,3] = 0 ∧
    residual [9,5,2] = 0 ∧
    residual [9,6] = 0 ∧
    residual [10,3,3] = 0 ∧
    residual [10,4,2] = 0 ∧
    residual [10,5] = 0 ∧
    residual [11,3,2] = 0 ∧
    residual [11,4] = 0 ∧
    residual [12,3] = 0 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact h.2.1
  · exact separated h 6 [5,4] (by decide) (by norm_num)
      (by norm_num) (by norm_num)
  · exact separated h 6 [6,3] (by decide) (by norm_num)
      (by norm_num) (by norm_num)
  · exact separated h 7 [4,4] (by decide) (by norm_num)
      (by norm_num) (by norm_num)
  · exact separated h 7 [5,3] (by decide) (by norm_num)
      (by norm_num) (by norm_num)
  · exact h.2.2.1
  · exact separated h 8 [4,3] (by decide) (by norm_num)
      (by norm_num) (by norm_num)
  · exact separated h 8 [5,2] (by decide) (by norm_num)
      (by norm_num) (by norm_num)
  · exact separated h 8 [6] (by decide) (by norm_num)
      (by norm_num) (by norm_num)
  · exact separated h 9 [3,3] (by decide) (by norm_num)
      (by norm_num) (by norm_num)
  · exact separated h 9 [4,2] (by decide) (by norm_num)
      (by norm_num) (by norm_num)
  · exact separated h 9 [5] (by decide) (by norm_num)
      (by norm_num) (by norm_num)
  · exact separated h 10 [3,2] (by decide) (by norm_num)
      (by norm_num) (by norm_num)
  · exact separated h 10 [4] (by decide) (by norm_num)
      (by norm_num) (by norm_num)
  · exact separated h 11 [3] (by decide) (by norm_num)
      (by norm_num) (by norm_num)

theorem four_mixed (h : Seed) :
    residual [10,3,2,2] = 0 ∧
    residual [9,4,2,2] = 0 ∧
    residual [9,3,3,2] = 0 ∧
    residual [8,5,2,2] = 0 ∧
    residual [8,4,3,2] = 0 ∧
    residual [8,3,3,3] = 0 ∧
    residual [7,6,2,2] = 0 ∧
    residual [7,5,3,2] = 0 ∧
    residual [7,4,4,2] = 0 ∧
    residual [7,4,3,3] = 0 ∧
    residual [6,5,4,2] = 0 ∧
    residual [6,5,3,3] = 0 ∧
    residual [6,4,4,3] = 0 ∧
    residual [5,4,4,4] = 0 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact separated h 9 [3,2,2] (by decide) (by norm_num)
      (by norm_num) (by norm_num)
  · exact separated h 8 [4,2,2] (by decide) (by norm_num)
      (by norm_num) (by norm_num)
  · exact separated h 8 [3,3,2] (by decide) (by norm_num)
      (by norm_num) (by norm_num)
  · exact separated h 7 [5,2,2] (by decide) (by norm_num)
      (by norm_num) (by norm_num)
  · exact separated h 7 [4,3,2] (by decide) (by norm_num)
      (by norm_num) (by norm_num)
  · exact separated h 7 [3,3,3] (by decide) (by norm_num)
      (by norm_num) (by norm_num)
  · exact h.2.2.2.1
  · exact separated h 6 [5,3,2] (by decide) (by norm_num)
      (by norm_num) (by norm_num)
  · exact separated h 6 [4,4,2] (by decide) (by norm_num)
      (by norm_num) (by norm_num)
  · exact separated h 6 [4,3,3] (by decide) (by norm_num)
      (by norm_num) (by norm_num)
  · exact h.2.2.2.2.1
  · exact separated h 5 [5,3,3] (by decide) (by norm_num)
      (by norm_num) (by norm_num)
  · exact separated h 5 [4,4,3] (by decide) (by norm_num)
      (by norm_num) (by norm_num)
  · exact h.2.2.2.2.2.1

theorem five_mixed (h : Seed) :
    residual [7,5,2,2,2] = 0 ∧
    residual [6,5,3,2,2] = 0 ∧
    residual [6,4,3,3,2] = 0 ∧
    residual [5,4,4,3,2] = 0 ∧
    residual [5,4,3,3,3] = 0 ∧
    residual [6,3,3,3,3] = 0 ∧
    residual [6,4,4,2,2] = 0 ∧
    residual [7,4,3,2,2] = 0 ∧
    residual [7,3,3,3,2] = 0 ∧
    residual [8,3,3,2,2] = 0 ∧
    residual [8,4,2,2,2] = 0 ∧
    residual [9,3,2,2,2] = 0 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact h.2.2.2.2.2.2.1
  · exact separated h 5 [5,3,2,2] (by decide) (by norm_num)
      (by norm_num) (by norm_num)
  · exact separated h 5 [4,3,3,2] (by decide) (by norm_num)
      (by norm_num) (by norm_num)
  · exact h.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.1
  · exact separated h 5 [3,3,3,3] (by decide) (by norm_num)
      (by norm_num) (by norm_num)
  · exact h.2.2.2.2.2.2.2.2.2.1
  · exact separated h 6 [4,3,2,2] (by decide) (by norm_num)
      (by norm_num) (by norm_num)
  · exact separated h 6 [3,3,3,2] (by decide) (by norm_num)
      (by norm_num) (by norm_num)
  · exact separated h 7 [3,3,2,2] (by decide) (by norm_num)
      (by norm_num) (by norm_num)
  · exact separated h 7 [4,2,2,2] (by decide) (by norm_num)
      (by norm_num) (by norm_num)
  · exact separated h 8 [3,2,2,2] (by decide) (by norm_num)
      (by norm_num) (by norm_num)

theorem first_primitive (h : Seed) : Cubic.FourFour := by
  apply mixed_iff.mp
  obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t15⟩ := short_mixed h
  obtain ⟨w0,w1,w2,w3,w4,w5,w6,w7,w8,w9,w10,w11,w12,w13⟩ := four_mixed h
  obtain ⟨x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11⟩ := five_mixed h
  unfold mixedResidual
  rw [t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,
    t12,t13,t15,w0,w1,w2,w3,w4,w5,w6,w7,w8,
    w9,w10,w11,w12,w13,x0,x1,x2,x3,x4,x5,x6,
    x7,x8,x9,x10,x11]
  ring

theorem pair_recovered (h : Seed) : residual [12,2,2] = 0 := by
  have hz := weighted_iff.mpr (first_primitive h)
  obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t15⟩ := short_mixed h
  unfold weightedResidual at hz
  rw [t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,
    t12,t13,t15] at hz
  linarith only [hz]

theorem short_five (P : PsiTheory) (h : Seed) :
    ShortReadings P (fun _ => 0) := by
  have a := short_residuals P
  obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t15⟩ := short_mixed h
  unfold ShortReadings at a
  rw [pair_recovered h,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,
    t12,t13,t15] at a
  exact a

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Quintic
