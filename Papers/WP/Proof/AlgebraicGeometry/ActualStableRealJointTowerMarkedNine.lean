import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointTowerMarkedPair
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointTowerMarkedQuad
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointTowerMarkedLong
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointQuinticComplete

/-! The nineteen separated tests of length at most five used by the marked calculation. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Quintic

open Universal Polynomial WP.Analysis.DifferentialPolynomials

local notation "P" => topologicalPsiTheory

variable (hp : Cubic.FourFour)
  (h4 : ∀ i : ℕ, mixedGap P 4 (1 :: List.replicate i 0) ((3 * 4 - 3) + i) = 0)
  (h5 : ∀ i : ℕ, mixedGap P 5 (1 :: List.replicate i 0) ((3 * 5 - 3) + i) = 0)

include hp h4 h5 in
theorem marked_nine_small (ha :
    residual [11, 4] = 0 ∧
    residual [10, 4, 2] = 0 ∧
    residual [10, 3, 3] = 0 ∧
    residual [9, 4, 3] = 0 ∧
    residual [7, 6, 3] = 0 ∧
    residual [7, 5, 4] = 0 ∧
    residual [10, 5] = 0 ∧
    residual [9, 5, 2] = 0 ∧
    residual [9, 4, 2, 2] = 0 ∧
    residual [9, 3, 3, 2] = 0 ∧
    residual [8, 5, 2, 2] = 0 ∧
    residual [8, 4, 3, 2] = 0 ∧
    residual [8, 3, 3, 3] = 0 ∧
    residual [7, 4, 4, 2] = 0 ∧
    residual [6, 5, 3, 3] = 0 ∧
    residual [6, 4, 4, 3] = 0 ∧
    residual [8, 4, 2, 2, 2] = 0 ∧
    residual [8, 3, 3, 2, 2] = 0 ∧
    residual [7, 4, 3, 2, 2] = 0) : NineRemaining := by
  obtain ⟨u0,u1,u2,u3,u4,u5,u6,u7,u8,u9,u10,u11,u12,u13,u14,u15,u16,u17,u18⟩ := ha
  have e0 := marked_6_5_5 hp h4 h5
  have e1 := marked_8_6_2 h4 h5
  have e2 := marked_7_6_2_2 hp h4 h5
  have e3 := marked_6_5_4_2 hp h4 h5
  have e4 := marked_5_4_4_4 hp h4 h5
  have e5 := marked_7_5_2_2_2 hp h4 h5
  have e6 := marked_5_4_4_3_2 hp h4 h5
  have e7 := marked_5_4_3_3_3 hp h4 h5
  have e8 := marked_4_3_3_3_3_3 hp h4 h5
  simp only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17,
      u18, mul_zero, add_zero, sub_zero] at e0 e1 e2 e3 e4 e5 e6 e7 e8
  exact ⟨e0,e1,e2,e3,e4,e5,e6,e7,e8⟩

private theorem marked_separated (h : Slope.MixedTests 5) (k : ℤ) (d : List ℤ)
    (hm : 2 ≤ k - 1) (hd : ∀ i ∈ d, 2 ≤ i ∧ i ≤ k - 1)
    (ht : ((k - 1) :: d).sum = 3 * (5 : ℤ) - 3 + ((k - 1) :: d).length)
    (hr : ∃ i ∈ d, 3 ≤ i ∧ i + 2 ≤ k - 1) : residual (k :: d) = 0 := by
  simpa [residual, sub_eq_zero] using h (k - 1) d hm hd ht hr

include hp h4 h5 in
theorem marked_nine (h : Slope.MixedTests 5) : NineRemaining := by
  apply marked_nine_small hp h4 h5
  simp (disch := norm_num) only [marked_separated h, and_self]

include hp h4 h5 in
theorem marked_from_five : Quartic.FromFive ↔ Separated := by
  rw [from_five_iff_degree]
  exact ⟨fun h => h.2.2, fun h =>
    ⟨Cubic.degree_iff_four_four.mpr hp,marked_nine hp h4 h5 (h 5 le_rfl),h⟩⟩

open Descendant

include hp h4 h5 in
theorem actual_dvv_iff_marked :
    (∀ (g pivot : ℕ) (d : List ℤ), (∀ k ∈ d, 0 ≤ k) → 2 ≤ complexity g (d.length + 1) →
      weighted geometricPsi g ((pivot : ℤ) :: d) = dvvRHS geometricPsi g pivot d) ↔
      Separated :=
  actual_dvv_iff_from_five.trans (marked_from_five hp h4 h5)

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Quintic
