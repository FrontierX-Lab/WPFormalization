import Papers.WP.Proof.Geometry.ActualPeriodicAxisNestedShore
import Papers.WP.Proof.Geometry.OrientedBoundaryReflectionLift
import Papers.WP.Proof.Geometry.FrameOrientation

/-! The lift at each endpoint of an actual same-shore return lies in the
same original chamber. Its closing deck and physical orientation are
fixed by the named original signed cuff. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.Geometry.HyperbolicModel.FiniteCut

open PrimitiveAxisBridge ConvexDomain Axial
open WP.Geometry.HyperbolicGaussBonnet

/-- Reversing the actual axis through its quarter-turn switches the
strict physical real half-plane while staying on the same line. -/
theorem actual_reversed_axis_frame_negative_side_iff
    (P : SL(2, ℝ)) (z : ℍ) :
    (((P * Classification.quarterTurn)⁻¹) • z).re < 0 ↔ 0 < (P⁻¹ • z).re := by
  let J := Classification.quarterTurn⁻¹
  have h00 : J 0 0 = 0 := by
    change Classification.quarterTurn⁻¹ 0 0 = 0
    rw [Classification.quarterTurn_inv_val]
    rfl
  have h11 : J 1 1 = 0 := by
    change Classification.quarterTurn⁻¹ 1 1 = 0
    rw [Classification.quarterTurn_inv_val]
    rfl
  rw [mul_inv_rev,mul_smul]
  change (J • (P⁻¹ • z)).re < 0 ↔ _
  obtain ⟨hRe,hDen⟩ := antidiagonal_re J h00 h11 (P⁻¹ • z)
  rw [hRe,div_lt_iff₀ hDen,zero_mul,neg_lt_zero]

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]

/-- Give a named original chamber wall the direction for which its
actual open cut component is on the left. -/
def actualInwardReturningFrame (z : ℍ) (c : Classes.Primitive Δ) (g : Δ) : SL(2, ℝ) :=
  if cutLiftSide Δ z c g then liftFrame Δ c g
  else liftFrame Δ c g * Classification.quarterTurn

omit [DiscreteTopology Δ] in
/-- Equal recorded shores give the exact same chosen axis direction
under the literal deck that carries the first lift to the second. -/
theorem actual_inward_returning_frame_same_side_translate (z : ℍ)
    (c : Classes.Primitive Δ) (g j : Δ)
    (h : cutLiftSide Δ z c g = cutLiftSide Δ z c j) :
    actualInwardReturningFrame Δ z c j =
      ((j * g⁻¹ : Δ) : SL(2, ℝ)) * actualInwardReturningFrame Δ z c g := by
  have hFrame : liftFrame Δ c j = ((j * g⁻¹ : Δ) : SL(2, ℝ)) * liftFrame Δ c g := by
    simp only [liftFrame,Subgroup.coe_mul,Subgroup.coe_inv,mul_assoc]
    rw [← mul_assoc (g : SL(2, ℝ))⁻¹,inv_mul_cancel,one_mul]
  unfold actualInwardReturningFrame
  rw [h]
  cases cutLiftSide Δ z c j <;> simp only [Bool.false_eq_true,ite_false,ite_true,hFrame,mul_assoc]

omit [DiscreteTopology Δ] in
/-- The normalized frame at either end of a return places the same
actual component strictly on its negative-real side. -/
theorem actual_inward_returning_frame_negative
    (F : Finset (Classes.Primitive Δ)) (z : ℍ) (hz : z ∈ cutOpen Δ F)
    (c : Classes.Primitive Δ) (hc : c ∈ F) (g : Δ)
    (u : ℍ) (hu : u ∈ cutComponent Δ F z) :
    ((actualInwardReturningFrame Δ z c g)⁻¹ • u).re < 0 := by
  let P := liftFrame Δ c g
  have hStrict := component_oriented_strict Δ F z hz c hc g u hu
  change centerOrientedAffine (boundaryAxisAffine P) (klein z) (klein u) < 0 at hStrict
  by_cases h : boundaryAxisAffine P (klein z) < 0
  · have hFrame : actualInwardReturningFrame Δ z c g = P := by
      simp [actualInwardReturningFrame,cutLiftSide,show
        boundaryAxisAffine (liftFrame Δ c g) (klein z) < 0 from h,P]
    rw [hFrame]
    exact (boundaryAffine_neg_iff P u).mp (by simpa only
      [centerOrientedAffine,h,ite_true] using hStrict)
  · have hNot : ¬ boundaryAxisAffine (liftFrame Δ c g) (klein z) < 0 := h
    have hFrame : actualInwardReturningFrame Δ z c g = P * Classification.quarterTurn := by
      simp [actualInwardReturningFrame,cutLiftSide,hNot,P]
    rw [hFrame,actual_reversed_axis_frame_negative_side_iff]
    exact (boundaryAffine_pos_iff P u).mp (by simpa only
      [centerOrientedAffine,h,ite_false,ContinuousAffineMap.neg_apply,neg_lt_zero] using hStrict)

/-- A closing deck taking the initial original lifted cuff to the terminal
lift of the same named shore stabilizes the actual open chamber. -/
theorem actual_same_shore_closing_deck_stabilizes_piece
    (F : Finset (Classes.Primitive Δ))
    (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
      (Ico 0 (Classes.length Δ c)))
    (hd : ∀ c ∈ F, ∀ k ∈ F, c ≠ k → Disjoint (Classes.trace Δ c) (Classes.trace Δ k))
    (z : ℍ) (hz : z ∈ cutOpen Δ F) (c : Classes.Primitive Δ) (hc : c ∈ F)
    (g j d : Δ) (hg : axisLift Δ c g ⊆ frontier (pieceDomain Δ F z))
    (hj : axisLift Δ c j ⊆ frontier (pieceDomain Δ F z))
    (hSame : cutLiftSide Δ z c g = cutLiftSide Δ z c j)
    (hEnd : axisLift Δ c (d * g) = axisLift Δ c j) :
    d ∈ pieceStabilizer Δ F z := by
  have hJ : axisLift Δ c (d * g) ⊆ frontier (pieceDomain Δ F z) := hEnd.symm ▸ hj
  have hSide : cutLiftSide Δ z c g = cutLiftSide Δ z c (d * g) :=
    hSame.trans (original_same_line_cut_sign Δ c _ _ hEnd z).symm
  have hMem := cutLift_same_side_mem_pieceStabilizer Δ F hs hd z hz c hc
    g (d * g) hg hJ hSide
  simpa only [mul_assoc,mul_inv_cancel,mul_one] using hMem

end WP.Geometry.HyperbolicModel.FiniteCut
