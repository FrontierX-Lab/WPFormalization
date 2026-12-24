import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetTailAgreement
import Papers.WP.Proof.AlgebraicGeometry.ActualStableDiagonalPair

/-! The universal marked comparison satisfies a prescribed retraction exactly on the test locus. -/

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

namespace Tail

open Scheme.IdealSheafData

local notation:max "pt " K:max => Spec (CommRingCat.of K)

variable {A B C D S T U V W X : Scheme.{0}}

open SepTree.Cutting MarkedParameter

variable {F G : StableMarkedCurveFamily S g n} {p : A ⟶ S} (a : A ⟶ F.prestable.curve)
    (c : G.prestable.curve ⟶ A)
    (ha : a ≫ F.prestable.projection = p) (hc : c ≫ p = G.prestable.projection)
    {Y : Over S} (e : (actualStableMarkedIsomorphismFppfSheaf F G).obj.RepresentableBy Y)

abbrev agreement : pullback p Y.hom ⟶ A :=
  fibreMap Y.hom a ha ≫ diagonalRightMap F G e ≫ c

def test (x : B ⟶ S) (u : cartesianStableFamily F x ⟶ cartesianStableFamily G x) : Prop :=
  fibreMap x a ha ≫ u.iso.hom ≫ fibreMap x c hc = 𝟙 _

def read {x : B ⟶ S} (y : Over.mk x ⟶ Y) :
    cartesianStableFamily F x ⟶ cartesianStableFamily G x := e.homEquiv y

theorem read_formula {x : B ⟶ S} (y : Over.mk x ⟶ Y) :
    (read e y).iso.hom ≫ pullback.fst G.prestable.projection x =
      restriction F.prestable.projection y ≫ diagonalRightMap F G e := by
  have h : (actualStableMarkedIsomorphismFppfSheaf F G).obj.map y.op
      (e.homEquiv (𝟙 Y)) = e.homEquiv y := by
    rw [← e.homEquiv_comp,Category.comp_id]
  change total F G (T := Over.mk x) (e.homEquiv y) ≫ _ = _
  rw [← h]
  exact stableMarkedPullHomRestriction_fst F G Y.hom Y.hom (e.homEquiv (𝟙 Y)) y.left
    x x (Over.w y) (Over.w y)

set_option maxHeartbeats 1200000 in
-- The two pullbacks of the section-retraction equation use different presentations.
theorem test_iff {x : B ⟶ S} (y : Over.mk x ⟶ Y) :
    test a c ha hc x (read e y) ↔
      pullback.fst (pullback.snd p Y.hom) y.left ≫ agreement a c ha e =
        pullback.fst (pullback.snd p Y.hom) y.left ≫ pullback.fst p Y.hom := by
  have hi : IsPullback (restriction p y) (pullback.snd p x)
      (pullback.snd p Y.hom) y.left := by
    apply IsPullback.of_right _ (restriction_snd p y) (IsPullback.of_hasPullback p Y.hom)
    rw [restriction_fst,Over.w]
    exact IsPullback.of_hasPullback _ _
  have he : restriction p y ≫ fibreMap Y.hom a ha =
      fibreMap x a ha ≫ restriction F.prestable.projection y := by
    apply pullback.hom_ext
    · rw [Category.assoc,fibreMap_fst,← Category.assoc,restriction_fst,Category.assoc,
        restriction_fst]
      exact (fibreMap_fst x a ha).symm
    rw [Category.assoc,fibreMap_snd,restriction_snd,Category.assoc,restriction_snd,
      ← Category.assoc]
    exact congrArg (· ≫ y.left) (fibreMap_snd x a ha).symm
  rw [← cancel_epi hi.isoPullback.hom,← Category.assoc,hi.isoPullback_hom_fst,
    ← Category.assoc hi.isoPullback.hom,hi.isoPullback_hom_fst,restriction_fst]
  have hu : restriction p y ≫ agreement a c ha e =
      (fibreMap x a ha ≫ (read e y).iso.hom ≫ fibreMap x c hc) ≫ pullback.fst p x := by
    unfold agreement
    rw [← Category.assoc,he,Category.assoc,← Category.assoc (restriction _ _),
      ← read_formula,Category.assoc,Category.assoc,Category.assoc,fibreMap_fst]
  rw [hu]
  constructor
  · intro h
    rw [show _ = _ from h,Category.id_comp]
    rfl
  intro h
  apply pullback.hom_ext
  · rw [Category.id_comp]
    exact h
  have hh : (read e y).iso.hom ≫ pullback.snd _ _ =
      pullback.snd F.prestable.projection x := (read e y).hom_over
  rw [Category.assoc,Category.assoc,fibreMap_snd,hh,fibreMap_snd,Category.id_comp]

end Tail


end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
