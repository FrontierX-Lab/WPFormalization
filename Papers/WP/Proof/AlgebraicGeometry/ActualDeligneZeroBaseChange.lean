import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneFamilyZeroPullback

/-! Base change on the affine coefficient rings of stable curves. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.Geometry.GroundSections WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne.Split

local notation:max "pt " K:max => Spec (CommRingCat.of K)

open ArbitraryLogarithmic WP.Geometry.Prestable

variable {X Y Z : Scheme.{0}} {ι : Type}

namespace Vanishing

variable {R T : Type} [CommRing R] [CommRing T] {g n d : ℕ}
    (F : StableMarkedCurveFamily (pt R) g n)
local notation "A" => actualStableLogarithmicFiniteFrames_arbitraryBase F
local notation "q" => F.prestable.projection
local notation "X₀" => F.prestable.curve
variable {G : StableMarkedCurveFamily (pt T) g n}
local notation "B" => actualStableLogarithmicFiniteFrames_arbitraryBase G
local notation "L" => actualStableCanonicalLogarithmicLine_arbitraryBase

theorem as_pull (z : pt T ⟶ pt R) :
    let D := cartesianStableFamily F z
    let C := actualStableLogarithmicFiniteFrames_arbitraryBase D
    actualRankOneSectionRing_groundPullbackToFrames (charts F) (A).frame (charts D) C.frame
      q D.prestable.projection (pullback.fst q z)
      (actualStableCanonicalLogarithmicLine_baseChangeIso_arbitraryBase F z) (A).covers C.covers =
        pull F z := rfl

theorem as_forward {H : StableMarkedCurveFamily (pt R) g n} (e : F ≅ H) :
    let C := actualStableLogarithmicFiniteFrames_arbitraryBase H
    actualRankOneSectionRing_groundPullbackToFrames (charts F) (A).frame (charts H) C.frame
      q H.prestable.projection e.inv.iso.hom
      (actualStableCanonicalLogarithmicLine_familyIso_arbitraryBase (F := F) (H := H) e.inv)
      (A).covers C.covers = forward e := rfl

theorem ideal_leg (f : G.prestable.curve ⟶ X₀) [QuasiCompact f]
    (b : (Scheme.Modules.pullback f).obj (L F) ≅ L G)
    (v : actualStablePowerPiece F d) (w : actualStablePowerPiece G d)
    (h : actualRankOneSectionRing_groundPullbackToFrames (charts F) (A).frame
      (charts G) (B).frame q G.prestable.projection f b (A).covers (B).covers v.val = w.val) :
    (ideal F v).comap f = ideal G w :=
  ideal_change F (G := G) f b v w h

theorem ideal_pull (z : pt T ⟶ pt R) (v : actualStablePowerPiece F d)
    (w : actualStablePowerPiece (cartesianStableFamily F z) d)
    (h : pull F z v.val = w.val) :
    (ideal F v).comap (pullback.fst q z) = ideal (cartesianStableFamily F z) w := by
  let _ : IsAffineHom z := isAffineHom_of_isAffine _
  have h' := (RingHom.congr_fun (as_pull F z) v.val).trans h
  have hc : QuasiCompact (pullback.fst q z) := inferInstance
  exact ideal_leg F (G := cartesianStableFamily F z) (pullback.fst q z)
    (actualStableCanonicalLogarithmicLine_baseChangeIso_arbitraryBase F z) v w h'

theorem ideal_forward {H : StableMarkedCurveFamily (pt R) g n} (e : F ≅ H)
    (v : actualStablePowerPiece F d) (w : actualStablePowerPiece H d)
    (h : forward e v.val = w.val) :
    (ideal F v).comap e.inv.iso.hom = ideal H w := by
  have h' := (RingHom.congr_fun (as_forward F e) v.val).trans h
  exact ideal_leg F (G := H) e.inv.iso.hom
    (actualStableCanonicalLogarithmicLine_familyIso_arbitraryBase (F := F) (H := H) e.inv)
    v w h'

end Vanishing

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Split
