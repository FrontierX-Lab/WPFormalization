import Papers.WP.Proof.AlgebraicGeometry.ActualClutchLoopTensorSquare

/-! The smooth and nodal affine charts commute with the actual field restriction. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.Prestable WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison

namespace WP.AlgebraicGeometry.MarkedCurves.Clutch.Loop

variable {K : Type} [Field K] {X Y Z : Scheme.{0}} {g n : ℕ}
local notation "k" => Spec (CommRingCat.of K)
local notation "o" => IsLocalRing.closedPoint K
variable {B : Type} [CommRing B] [Algebra K B]
local notation:max "pt " A:max => Spec (CommRingCat.of A)
namespace Pinch

variable {q : X ⟶ pt K} {a b : pt K ⟶ X} (P : Pinch q a b)
open TensorProduct Scalar SepTree.Cutting

variable (L : Type) [Field L] [Algebra K L]
local notation "A" => L ⊗[K] P.ring
local notation "F" => baseChangedAugmentation (T := L) P.f
local notation "G" => baseChangedAugmentation (T := L) P.l
local notation "E" => AlgHom.equalizer (F) (G)
local notation "β" => Spec.algebraMap K L
local notation "α" => pullback.fst q (β)
local notation "γ" => pullback.fst P.d (β)
local notation "m'" => fibreMap (β) P.m P.over_base

abbrev smoothChart : pt A ⟶ pullback q (β) := raised (ringMap_pb L) P.hq

abbrev nodeChart : pt E ⟶ pullback P.d (β) := raised (fromEq_pb L P.f P.l) P.hd

theorem smoothChart_pb : IsPullback (P.smoothChart L) (ringMap L) (α) P.u :=
  raised_pb (ringMap_pb L) P.hq

theorem nodeChart_pb : IsPullback (P.nodeChart L) (fromEq L P.f P.l) (γ) P.j :=
  raised_pb (fromEq_pb L P.f P.l) P.hd

theorem smooth_ground : P.smoothChart L ≫ pullback.snd q (β) = Spec.algebraMap L (A) :=
  raised_snd (ringMap_pb L) P.hq

theorem node_ground : P.nodeChart L ≫ pullback.snd P.d (β) = Spec.algebraMap L (E) :=
  raised_snd (fromEq_pb L P.f P.l) P.hd

theorem smooth_open : IsOpenImmersion (P.smoothChart L) := raised_open _ _

theorem node_open : IsOpenImmersion (P.nodeChart L) := raised_open _ _

theorem chart_compat : P.smoothChart L ≫ (m') = Spec.algebraMap (E) (A) ≫ P.nodeChart L := by
  apply pullback.hom_ext
  · rw [Category.assoc,fibreMap_fst,← Category.assoc,(P.smoothChart_pb L).w,
      Category.assoc,P.local_map.w,Category.assoc,(P.nodeChart_pb L).w,
      ← Category.assoc (Spec.algebraMap _ _),square,Category.assoc]
  rw [Category.assoc,fibreMap_snd,Category.assoc,P.smooth_ground,P.node_ground,compatible]

theorem chart_local :
    IsPullback (P.smoothChart L) (Spec.algebraMap (E) (A)) (m') (P.nodeChart L) := by
  refine IsPullback.of_right ?_ (P.chart_compat L) (fibreMap_pullback (β) P.m P.over_base).flip
  rw [(P.smoothChart_pb L).w,(P.nodeChart_pb L).w]
  exact (square_pb L P.f P.l).flip.paste_horiz P.local_map

theorem chart_section {f : P.ring →ₐ[K] K} {c : pt K ⟶ X} (hc : point f ≫ P.u = c)
    {t : pt L ⟶ pullback q (β)} (ht : t ≫ (α) = (β) ≫ c)
    (ht' : t ≫ pullback.snd q (β) = 𝟙 _) :
    point (baseChangedAugmentation (T := L) f) ≫ P.smoothChart L = t := by
  apply pullback.hom_ext
  · rw [Category.assoc,(P.smoothChart_pb L).w,← Category.assoc,ringMap_point,
      Category.assoc,hc,ht]
  rw [Category.assoc,P.smooth_ground,ht',point_ground]

end Pinch

end WP.AlgebraicGeometry.MarkedCurves.Clutch.Loop
