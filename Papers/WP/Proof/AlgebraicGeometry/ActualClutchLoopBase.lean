import Papers.WP.Proof.AlgebraicGeometry.ActualClutchLoopFieldOpen

/-! The literal pullback of the glued curve is obtained by pinching the two pulled marks. -/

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

def baseExtension (ha : a ≫ q = 𝟙 _) (hb : b ≫ q = 𝟙 _)
    {t u : pt L ⟶ pullback q (β)} (ht : t ≫ (α) = (β) ≫ a)
    (ht' : t ≫ pullback.snd q (β) = 𝟙 _) (hu : u ≫ (α) = (β) ≫ b)
    (hu' : u ≫ pullback.snd q (β) = 𝟙 _) :
    Pinch (pullback.snd q (β)) t u where
  Y := pullback P.d (β)
  d := pullback.snd P.d (β)
  m := (m')
  over_base := fibreMap_snd _ _ _
  ring := CommRingCat.of (A)
  alg := inferInstanceAs (Algebra L (A))
  ft := inferInstanceAs (Algebra.FiniteType L (A))
  sm := MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension 1)
    (ringMap_pb L) P.sm
  f := (F)
  l := (G)
  ne := distinct L _ _ P.ne
  u := P.smoothChart L
  j := P.nodeChart L
  hu := P.smooth_open L
  hj := P.node_open L
  a_eq := P.chart_section L P.a_eq ht ht'
  b_eq := P.chart_section L P.b_eq hu hu'
  hq := P.smooth_ground L
  hd := P.node_ground L
  local_map := P.chart_local L
  V := P.unmodified L
  w := P.into L
  hw := P.into_open L
  complement := by
    intro x
    change (α) x ∈ P.V ↔ _
    rw [P.complement]
    exact and_congr (not_congr (preimage_point L ha ht ht' x))
      (not_congr (preimage_point L hb hu hu' x))
  local_id := P.into_local L
  covers := P.field_covers L

end Pinch

end WP.AlgebraicGeometry.MarkedCurves.Clutch.Loop
