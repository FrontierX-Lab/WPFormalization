import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetHorizontal

/-! Evaluate a pulled test form directly inside the oriented product integral. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MeasureTheory Filter WP.Geometry.Cohomology
open scoped ENNReal NNReal Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Collision
open WP.External.TopPairing Pieces

namespace FibrePatch
open Forget

variable {g n r k d e M N : ℕ} {ι κ : Type} {Y : ι → Family g n} {Z : κ → Family r k}
    {P : Pieces Y d} {Q : Pieces Z e} {R : P.Pairs} {S : Q.Pairs}
    {F : LocalMap (realDiagram S) (realDiagram R)}
    {U : FiniteCover P N} {V : FiniteCover Q M}
    {D : Subdivision e M N} {h : e = d + 1}


namespace Aligned

variable (J : Aligned F U V D h) {p q : ℕ}

include J in
theorem pulled (ho : Oriented D) (hp : p + q = 2 * e) (β : (realDiagram S).forms p)
    (α : (realDiagram R).closedForms q) (i : Fin M) (j : Fin N) (z : Column d) :
    ((D.slices h).jac i j z : ℝ) *
      coefficient S V hp ((realDiagram S).wedge β (F.closed q α).val) i
        ((D.slices h).lift i j z) =
    localDensity h V D hp β i j z (α.val.val (U.normalized R j).target z.1) := by
  let B := D.patch i j z.2.1
  let x := coordinates h (z.1,z.2.2)
  let u := V.normalized S i
  let A := α.val.val (U.normalized R j).target z.1
  let v := fun l => Pi.basisFun ℝ (Fin (2 * e)) (Fin.cast hp l)
  unfold coefficient
  rw [OpenSmoothChartArrows.wedge_apply]
  change (B.weight x : ℝ) * (u.realWeight (B.fn x) *
    actualRealContinuousWedge p q (β.val u.target (B.fn x))
      ((F.closed q α).val.val u.target (B.fn x)) v) = localDensity h V D hp β i j z A
  unfold localDensity
  dsimp only
  by_cases hx : x ∈ B.dom
  · rw [Set.indicator_of_mem hx]
    have hd : 0 < (B.deriv x).det := ho i j z.2.1 x hx
    have hb : (B.weight x : ℝ) = (B.deriv x).det * (B.share (B.fn x) : ℝ) := by
      rw [Patch.weight, Patch.jac, Set.indicator_of_mem hx, NNReal.coe_mul,
        Real.coe_toNNReal _ (abs_nonneg _), abs_of_pos hd]
    rw [hb]
    by_cases hs : (B.share (B.fn x) : ℝ) = 0
    · change _ = (B.share (B.fn x) : ℝ) * u.realWeight (B.fn x) * _
      rw [hs, mul_zero, zero_mul, zero_mul, zero_mul]
    by_cases hw : u.realWeight (B.fn x) = 0
    · change _ = (B.share (B.fn x) : ℝ) * u.realWeight (B.fn x) * _
      rw [hw, zero_mul, mul_zero, mul_zero, zero_mul]
    have hj : B.weight x ≠ 0 := by
      intro ha
      exact mul_ne_zero hd.ne' hs (hb.symm.trans (by rw [ha, NNReal.coe_zero]))
    obtain ⟨L,hl,hc⟩ := J.horizontal α i j z hj hw
    change (F.closed q α).val.val u.target (B.fn x) = A.compContinuousLinearMap L at hc
    rw [hc]
    have hh := horizontal_wedge hp (Pi.basisFun ℝ (Fin (2 * e))) (B.deriv x) L
      (projection h) hl (β.val u.target (B.fn x)) A
    change _ = (B.share (B.fn x) : ℝ) * u.realWeight (B.fn x) *
      actualRealContinuousWedge p q
        ((β.val u.target (B.fn x)).compContinuousLinearMap (B.deriv x))
        (A.compContinuousLinearMap (projection h)) v
    rw [show actualRealContinuousWedge p q
      ((β.val u.target (B.fn x)).compContinuousLinearMap (B.deriv x))
      (A.compContinuousLinearMap (projection h)) v = _ from hh]
    unfold v
    ring
  · rw [Set.indicator_of_notMem hx, Patch.weight, Patch.jac, Set.indicator_of_notMem hx,
      zero_mul, NNReal.coe_zero, zero_mul]

end Aligned

end FibrePatch

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Collision
