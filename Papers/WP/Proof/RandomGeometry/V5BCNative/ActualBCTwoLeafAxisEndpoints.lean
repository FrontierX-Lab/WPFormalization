import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualBCTwoLeafFoldMatrices
import Mathlib.Topology.Order.IntermediateValue

/-! The two cyclic orders of the same child-fold word have nested ideal
endpoints in the original cubic frame. -/

noncomputable section
set_option autoImplicit false

open Set
open scoped MatrixGroups

namespace WP.V5.Brownian.BC.FiniteForestGeometry

/-- The numerator expressing that the ideal real point is fixed by the
original Möbius transformation. -/
def bcFoldFixedPolynomial (M : SL(2, ℝ)) (z : ℝ) : ℝ :=
  M 1 0 * z^2 + (M 1 1 - M 0 0) * z - M 0 1

theorem bc_fold_fixed_polynomial_of_child_product (x y z : ℝ) (hx : 0 < x) (hy : 0 < y) :
    -(x*y) * bcFoldFixedPolynomial
        (bcChildFoldSL 1 (Real.log y) * bcChildFoldSL 2 (-Real.log x)) z =
      (2*x+2*y+1)*z^2 + (x^2-2*x-(y+1)^2)*z-x^2 := by
  unfold bcFoldFixedPolynomial
  change -(x*y) * (((bcChildFoldSL 1 (Real.log y) * bcChildFoldSL 2 (-Real.log x)).val 1 0)*z^2
    + ((bcChildFoldSL 1 (Real.log y) * bcChildFoldSL 2 (-Real.log x)).val 1 1 -
      (bcChildFoldSL 1 (Real.log y) * bcChildFoldSL 2 (-Real.log x)).val 0 0)*z -
      (bcChildFoldSL 1 (Real.log y) * bcChildFoldSL 2 (-Real.log x)).val 0 1) = _
  rw [Matrix.SpecialLinearGroup.coe_mul,bc_left_fold_matrix y hy,bc_right_fold_matrix x hx]
  norm_num [Matrix.mul_apply,Fin.sum_univ_two]
  field_simp [hx.ne',hy.ne']
  ring

theorem bc_fold_fixed_polynomial_of_swapped_child_product (x y z : ℝ)
    (hx : 0 < x) (hy : 0 < y) :
    (x*y) * bcFoldFixedPolynomial
        (bcChildFoldSL 2 (-Real.log x) * bcChildFoldSL 1 (Real.log y)) z =
      z^2 + (x*(x+2)-(y+1)^2)*z-(2*x*(y+1)^2+x^2*(2*y+1)) := by
  unfold bcFoldFixedPolynomial
  change (x*y) * (((bcChildFoldSL 2 (-Real.log x) * bcChildFoldSL 1 (Real.log y)).val 1 0)*z^2
    + ((bcChildFoldSL 2 (-Real.log x) * bcChildFoldSL 1 (Real.log y)).val 1 1 -
      (bcChildFoldSL 2 (-Real.log x) * bcChildFoldSL 1 (Real.log y)).val 0 0)*z -
      (bcChildFoldSL 2 (-Real.log x) * bcChildFoldSL 1 (Real.log y)).val 0 1) = _
  rw [Matrix.SpecialLinearGroup.coe_mul,bc_left_fold_matrix y hy,bc_right_fold_matrix x hx]
  norm_num [Matrix.mul_apply,Fin.sum_univ_two]
  field_simp [hx.ne',hy.ne']
  ring

private theorem bc_exists_zero_between {f : ℝ → ℝ} (hf : Continuous f) {a b : ℝ}
    (hab : a < b) (hs : f a * f b < 0) : ∃ u ∈ Ioo a b, f u = 0 := by
  have hz : 0 ∈ uIcc (f a) (f b) := by
    rw [uIcc]
    rcases mul_neg_iff.mp hs with ⟨h₀,h₁⟩ | ⟨h₀,h₁⟩
    · exact ⟨(min_le_right _ _).trans h₁.le,h₀.le.trans (le_max_left _ _)⟩
    · exact ⟨(min_le_left _ _).trans h₀.le,h₁.le.trans (le_max_right _ _)⟩
  obtain ⟨u,hu,he⟩ := intermediate_value_uIcc hf.continuousOn hz
  rw [uIcc_of_le hab.le] at hu
  refine ⟨u,⟨lt_of_le_of_ne hu.1 ?_,lt_of_le_of_ne hu.2 ?_⟩,he⟩
  · intro hu'
    rw [hu',he,zero_mul] at hs
    exact (lt_irrefl 0) hs
  · intro hu'
    rw [←hu',he,mul_zero] at hs
    exact (lt_irrefl 0) hs

/-- In the cubic chart the incoming and outgoing endpoints of the child
product lie strictly between the two finite ends of the crossed fold sides. -/
theorem bc_child_fold_product_fixed_endpoints (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    let A := bcChildFoldSL 1 (Real.log y)
    let B := bcChildFoldSL 2 (-Real.log x)
    ∃ u ∈ Ioo (-x) 0, ∃ v ∈ Ioo 1 (y+1),
      bcFoldFixedPolynomial (A*B) u = 0 ∧ bcFoldFixedPolynomial (A*B) v = 0 := by
  intro A B
  let f (z : ℝ) := (2*x+2*y+1)*z^2 + (x^2-2*x-(y+1)^2)*z-x^2
  have hf : Continuous f := by unfold f; fun_prop
  have hS : 0 < (x+y+1)^2 := by positivity
  have hL : f (-x) = x*(x+y+1)^2 := by unfold f; ring
  have hO : f 0 = -x^2 := by simp [f]
  have hI : f 1 = -y^2 := by unfold f; ring
  have hR : f (y+1) = y*(x+y+1)^2 := by unfold f; ring
  obtain ⟨u,hu,hFu⟩ := bc_exists_zero_between hf (show -x < 0 by linarith) (by
    rw [hL,hO]
    exact mul_neg_of_pos_of_neg (mul_pos hx hS) (neg_lt_zero.mpr (sq_pos_of_pos hx)))
  obtain ⟨v,hv,hFv⟩ := bc_exists_zero_between hf (show 1 < y+1 by linarith) (by
    rw [hI,hR]
    exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr (sq_pos_of_pos hy)) (mul_pos hy hS))
  refine ⟨u,hu,v,hv,?_,?_⟩
  · exact (mul_eq_zero.mp ((bc_fold_fixed_polynomial_of_child_product x y u hx hy).trans hFu))
      |>.resolve_left (neg_ne_zero.mpr (mul_pos hx hy).ne')
  · exact (mul_eq_zero.mp ((bc_fold_fixed_polynomial_of_child_product x y v hx hy).trans hFv))
      |>.resolve_left (neg_ne_zero.mpr (mul_pos hx hy).ne')

private theorem bc_monic_positive_at_owned_endpoints (b c T : ℝ) (hT : 0 ≤ T) :
    let k := 1 + |b| + |c| + T
    T < k ∧ 0 < (-k)^2 + b*(-k) + c ∧ 0 < k^2 + b*k+c := by
  intro k
  have hk : 0 < k := by dsimp [k]; positivity
  have hK : 0 ≤ k - |b| - 1 := by
    dsimp [k]
    linarith [abs_nonneg c]
  have hM := mul_nonneg hK hk.le
  have hC := neg_abs_le c
  have h₀ := mul_le_mul_of_nonneg_right (neg_abs_le b) hk.le
  have h₁ := mul_le_mul_of_nonneg_right (le_abs_self b) hk.le
  have hlarge : |c| < k := by dsimp [k]; linarith [abs_nonneg b]
  have hTk : T < k := by dsimp [k]; linarith [abs_nonneg b,abs_nonneg c]
  exact ⟨hTk,by nlinarith only [hM,hC,h₁,hlarge],by nlinarith only [hM,hC,h₀,hlarge]⟩

/-- The cyclically shifted original word has endpoints outside both
child fold sides, strictly enclosing the two previous endpoints. -/
theorem bc_swapped_child_fold_product_fixed_endpoints (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    let A := bcChildFoldSL 1 (Real.log y)
    let B := bcChildFoldSL 2 (-Real.log x)
    ∃ u < -x, ∃ v > y+1,
      bcFoldFixedPolynomial (B*A) u = 0 ∧ bcFoldFixedPolynomial (B*A) v = 0 := by
  intro A B
  let b := x*(x+2)-(y+1)^2
  let c := -(2*x*(y+1)^2+x^2*(2*y+1))
  let T := x+y+1
  let k := 1 + |b| + |c| + T
  let f (z : ℝ) := z^2 + b*z+c
  have hf : Continuous f := by unfold f; fun_prop
  have hS : 0 < (x+y+1)^2 := by positivity
  have hL : f (-x) = -x*(x+y+1)^2 := by unfold f b c; ring
  have hR : f (y+1) = -y*(x+y+1)^2 := by unfold f b c; ring
  obtain ⟨hTk,hNeg,hPos⟩ := bc_monic_positive_at_owned_endpoints b c T (by dsimp [T]; positivity)
  have hkl : -k < -x := by change T < k at hTk; dsimp [T] at hTk; linarith
  have hkr : y+1 < k := by change T < k at hTk; dsimp [T] at hTk; linarith
  obtain ⟨u,hu,hFu⟩ := bc_exists_zero_between hf hkl (by
    rw [hL]
    exact mul_neg_of_pos_of_neg hNeg (mul_neg_of_neg_of_pos (by linarith) hS))
  obtain ⟨v,hv,hFv⟩ := bc_exists_zero_between hf hkr (by
    rw [hR]
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) hS) hPos)
  refine ⟨u,hu.2,v,hv.1,?_,?_⟩
  · exact (mul_eq_zero.mp
      ((bc_fold_fixed_polynomial_of_swapped_child_product x y u hx hy).trans hFu))
        |>.resolve_left (mul_pos hx hy).ne'
  · exact (mul_eq_zero.mp
      ((bc_fold_fixed_polynomial_of_swapped_child_product x y v hx hy).trans hFv))
        |>.resolve_left (mul_pos hx hy).ne'

end WP.V5.Brownian.BC.FiniteForestGeometry
