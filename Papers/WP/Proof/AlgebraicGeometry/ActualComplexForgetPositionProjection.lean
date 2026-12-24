import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetPositionChange

/-! The image of the new marking in the original target family on a comparison chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget

open WP.Geometry.Prestable WP.Geometry.Cohomology Pieces StableMarkedFamilyOver
open Clutch.Contract Filter
open scoped _root_.Topology ContDiff
local notation "k" => Spec (CommRingCat.of ℂ)

variable {g n d e : ℕ} {ι κ : Type} {Y : ι → Family g n} {Z : κ → Family g (n + 1)}

namespace Projection

open Fibre Fibre.Position

variable {hr : 2 < 2 * g + n} {P : Pieces Y d} {Q : Pieces Z e}
    (F : Projection (stableSystem hr) Q P) (i : Index Z)

def carrier : (F i).chart.W ⟶ (F i).chart.span.curve := by
  let _ := reduced_piece Q i
  let L := (F i).chart.span
  apply L.leftCart.lift (L.left ≫ mark hr (Q.family i)) (𝟙 _)
  rw [Category.assoc,show mark hr (Q.family i) ≫
    (old (stableSystem hr) Q i).family.prestable.projection = 𝟙 _ from mark_base hr _]
  exact (Category.comp_id L.left).trans (Category.id_comp _).symm

def position : (F i).chart.W ⟶ (P.family (F.onIndex i)).family.prestable.curve :=
  F.carrier i ≫ (F i).chart.span.toRight

theorem carrier_base : F.carrier i ≫ (F i).chart.span.projection = 𝟙 _ :=
  (F i).chart.span.leftCart.lift_snd _ _ _

theorem carrier_left :
    letI := reduced_piece Q i
    F.carrier i ≫ (F i).chart.span.toLeft = (F i).chart.span.left ≫ mark hr (Q.family i) := by
  let _ := reduced_piece Q i
  exact (F i).chart.span.leftCart.lift_fst _ _ _

theorem position_base : F.position i ≫ (P.family (F.onIndex i)).family.prestable.projection =
    (F i).chart.span.right := by
  let L := (F i).chart.span
  rw [position,Category.assoc,show L.toRight ≫
    (P.family (F.onIndex i)).family.prestable.projection = _ from L.rightCart.w,
    ← Category.assoc,carrier_base,Category.id_comp]

theorem projected_motion (hY : chartAtlas Y) (C : StableMarkedCurveFamily k g n)
    (y : Fibre.Jet.D ⟶ (F i).chart.W)
    (h : letI := reduced_piece Q i
         MovingMark hr (Q.family i) C (y ≫ (F i).chart.span.left)) :
    let L := (F i).chart.span
    y ≫ L.right = Jet.base ≫ Jet.red ≫ y ≫ L.right ∧
      y ≫ F.position i ≠ Jet.base ≫ Jet.red ≫ y ≫ F.position i := by
  let _ := reduced_piece Q i
  let L := (F i).chart.span
  have hu : (y ≫ F.carrier i) ≫ L.projection = y := by
    rw [Category.assoc,carrier_base,Category.comp_id]
  have hv : (y ≫ F.carrier i) ≫ L.toLeft = (y ≫ L.left) ≫ mark hr (Q.family i) := by
    rw [Category.assoc,carrier_left,Category.assoc]
  have he := Moves.transport (B := P.family (F.onIndex i)) h L y _ rfl hu hv
  rw [Category.assoc] at he
  exact Moves.rigid hr hY _ he

end Projection

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
