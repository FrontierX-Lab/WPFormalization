import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetPositionTangent

/-! Identification of the moving point with the fixed-fibre classification. -/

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

namespace Fibre.Position

variable {W T S : Scheme.{0}} {q : S ⟶ k} {p : T ⟶ k}
    {G : StableMarkedCurveFamily S g n} {F : StableMarkedCurveFamily T g n}
    (L : MarkedChartSpan q p G F W) (w : k ⟶ W)
    {x : k ⟶ S} {y : k ⟶ T} (hx : w ≫ L.left = x) (hy : w ≫ L.right = y)

def reindexed (hx : w ≫ L.left = x) (hy : w ≫ L.right = y) :
    cartesianStableFamily G x ⟶ cartesianStableFamily F y := by
  have m := (L.reindex w).onCartesianFamilies
  change cartesianStableFamily G (w ≫ L.left) ⟶ cartesianStableFamily F (w ≫ L.right) at m
  rw [hx,hy] at m
  exact m

theorem reindexed_point (v : W ⟶ L.curve) (hv : v ≫ L.projection = 𝟙 _)
    (u : k ⟶ (cartesianStableFamily G x).prestable.curve)
    (hp : u ≫ pullback.snd G.prestable.projection x = 𝟙 _)
    (he : u ≫ pullback.fst G.prestable.projection x = w ≫ v ≫ L.toLeft) :
    u ≫ (reindexed L w hx hy).iso.hom ≫ pullback.fst F.prestable.projection y =
      w ≫ v ≫ L.toRight := by
  subst x y
  let I := L.reindex w
  let t := pullback.lift (w ≫ v) (𝟙 k)
    (show (w ≫ v) ≫ L.projection = 𝟙 _ ≫ w by
      rw [Category.assoc,hv,Category.comp_id,Category.id_comp])
  have h : u ≫ I.leftCart.isoPullback.inv = t := by
    apply I.leftCart.hom_ext
    · rw [Category.assoc,I.leftCart.isoPullback_inv_fst]
      change u ≫ pullback.fst G.prestable.projection (w ≫ L.left) =
        t ≫ pullback.fst L.projection w ≫ L.toLeft
      rw [he,← Category.assoc t,pullback.lift_fst,Category.assoc]
    rw [Category.assoc,I.leftCart.isoPullback_inv_snd]
    exact hp.trans (pullback.lift_snd _ _ _).symm
  change u ≫ (I.leftCart.isoPullback.inv ≫ I.rightCart.isoPullback.hom) ≫
    pullback.fst F.prestable.projection I.right = _
  rw [Category.assoc,I.rightCart.isoPullback_hom_fst,← Category.assoc,h]
  change t ≫ pullback.fst L.projection w ≫ L.toRight = _
  rw [← Category.assoc,pullback.lift_fst,Category.assoc]

end Fibre.Position

namespace Projection

open Fibre Fibre.Position SepTree.Cutting Tail

variable {hr : 2 < 2 * g + n} {P : Pieces Y d} {Q : Pieces Z e}
    (F : Projection (stableSystem hr) Q P) (i : Index Z)

theorem fixed_position {z : Model e} (hz : z ∈ (Q i).coordinates.domain)
    {C : StableMarkedCurveFamily k g n} (u : P.curve (F.onIndex i) (F.onChart i z) ⟶ C) :
    (F.fixed i hz u).point ≫ u.iso.inv ≫
      pullback.fst (P.family (F.onIndex i)).family.prestable.projection
        ((P (F.onIndex i)).coordinates.point (F.onChart i z)) = (F i).point z ≫ F.position i := by
  let _ := reduced_piece Q i
  let B := F.fixed i hz u
  let a := B.source.prestable.marks 0 ≫ B.c
  let L := (F i).chart.span
  have hp : a ≫ pullback.snd (drop hr B.A).old.prestable.projection B.x = 𝟙 _ := by
    rw [show a = _ from rfl,Category.assoc,Lift.c,fibreMap_snd]
    exact B.source.prestable.section_eq _
  have he : a ≫ pullback.fst (drop hr B.A).old.prestable.projection B.x =
      (F i).point z ≫ F.carrier i ≫ L.toLeft := by
    rw [show a = _ from rfl,Category.assoc,Lift.c,fibreMap_fst,← Category.assoc,
      show B.source.prestable.marks 0 ≫ _ = _ from
        cartesianMarks_fst _ B.x _ B.A.family.prestable.section_eq 0,Category.assoc,
      carrier_left,← Category.assoc ((F i).point z),(F i).left _ hz]
    rfl
  change (B.source.prestable.marks 0 ≫ B.c ≫ ((F.contracted i hz).iso.hom ≫ u.iso.hom)) ≫
    u.iso.inv ≫ _ = _
  rw [Category.assoc,Category.assoc,Category.assoc,Iso.hom_inv_id_assoc,← Category.assoc]
  exact reindexed_point L ((F i).point z) ((F i).left _ hz) ((F i).right _ hz)
    (F.carrier i) (F.carrier_base i) a hp he

end Projection

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
