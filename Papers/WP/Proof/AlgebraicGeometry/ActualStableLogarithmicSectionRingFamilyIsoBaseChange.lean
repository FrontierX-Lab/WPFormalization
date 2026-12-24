import Papers.WP.Proof.AlgebraicGeometry.ActualRankOneSectionRingGroundComparison
import Papers.WP.Proof.AlgebraicGeometry.ActualStableCanonicalLogarithmicFamilyIsoScalarChange
import Papers.WP.Proof.AlgebraicGeometry.ActualStableLogarithmicSectionRingPullback
import Papers.WP.Proof.AlgebraicGeometry.ActualStableLogarithmicSectionRingFamilyIsoComposition

/-! Pullback on the actual original stable logarithmic powers respects
the scalar change of an exact marked-family isomorphism. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.AlgebraicGeometry.CurveGenus WP.Geometry.ModuleHomSheaf.Pullback

namespace WP.AlgebraicGeometry.MarkedCurves

private abbrev C {P : Type} [CommRing P] [IsLocallyNoetherian (Spec (CommRingCat.of P))]
    {g n : ℕ} (F : StableMarkedCurveFamily (Spec (CommRingCat.of P)) g n) :=
  actualStableLogarithmicFiniteFrames F

private abbrev U {P : Type} [CommRing P] [IsLocallyNoetherian (Spec (CommRingCat.of P))]
    {g n : ℕ} (F : StableMarkedCurveFamily (Spec (CommRingCat.of P)) g n) (i : Fin (C F).size) :=
  ((C F).opens i).val

variable {R S : Type} [CommRing R] [CommRing S]
  [IsLocallyNoetherian (Spec (CommRingCat.of R))] [IsLocallyNoetherian (Spec (CommRingCat.of S))]
  {g n : ℕ} {F H : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n}
  (f : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of R))

private abbrev F' := cartesianStableFamily F f
private abbrev H' := cartesianStableFamily H f
private abbrev pF := pullback.fst F.prestable.projection f
private abbrev pH := pullback.fst H.prestable.projection f

variable
  (a : MarkedFamilyIso H.prestable.projection F.prestable.projection
    H.prestable.marks F.prestable.marks)
  (a' : MarkedFamilyIso (H' (H := H) f).prestable.projection (F' (F := F) f).prestable.projection
    (H' (H := H) f).prestable.marks (F' (F := F) f).prestable.marks)
  (ha : a'.iso.hom ≫ pF (F := F) f = pH (H := H) f ≫ a.iso.hom)

set_option maxHeartbeats 1100000 in
-- Use the genuine four maps of the original finite frame section rings.
include ha in
/-- The original stable logarithmic section-ring comparisons commute around
the Cartesian square of an exact marked-family isomorphism. -/
theorem actualStableLogarithmicFiniteFrameSectionAlgebra_familyPullback_baseChange :
    (actualStableLogarithmicFiniteFrameSectionAlgebra_pullback H f).comp
      (actualStableLogarithmicFiniteFrameSectionAlgebra_familyPullback
        (R := R) (F := F) (H := H) a) =
    (actualStableLogarithmicFiniteFrameSectionAlgebra_familyPullback
      (R := S) (F := F' (F := F) f) (H := H' (H := H) f) a').comp
      (actualStableLogarithmicFiniteFrameSectionAlgebra_pullback F f) := by
  let E := H' (H := H) f
  let D := F' (F := F) f
  let q := F.prestable.projection
  let p := a.iso.hom
  let u := pH (H := H) f
  let v := pF (F := F) f
  let k := a'.iso.hom
  let M := actualStableCanonicalLogarithmicLine F
  let b₁ := actualStableCanonicalLogarithmicLine_familyIso (H := H) (F₀ := F) a
  let b₂ := actualStableCanonicalLogarithmicLine_baseChangeIso H f
  let b₀ := actualStableCanonicalLogarithmicLine_baseChangeIso F f
  let c := actualStableCanonicalLogarithmicLine_familyIso (H := E) (F₀ := D) a'
  let d₀ := (Scheme.Modules.pullbackComp u p).app M
  let d₁ := (Scheme.Modules.pullbackComp k v).app M
  let e := (Scheme.Modules.pullbackCongr ha).app M
  have hLine :
      d₁ ≪≫ e ≪≫ d₀.symm ≪≫ (Scheme.Modules.pullback u).mapIso b₁ ≪≫ b₂ =
        (Scheme.Modules.pullback k).mapIso b₀ ≪≫ c :=
    actualStableCanonicalLogarithmicLine_familyIso_baseChange f a a' ha
  have hCongr : e ≪≫ (d₀.symm ≪≫ (Scheme.Modules.pullback u).mapIso b₁ ≪≫ b₂) =
      d₁.symm ≪≫ (Scheme.Modules.pullback k).mapIso b₀ ≪≫ c := by
    simpa only [Iso.trans_assoc, Iso.symm_self_id_assoc] using
      congrArg (d₁.symm ≪≫ ·) hLine
  let pull₁ := actualRankOneSectionRing_groundPullbackToFrames (U F) (C F).frame
    (U H) (C H).frame q H.prestable.projection p b₁ (C F).covers (C H).covers
  let pull₂ := actualRankOneSectionRing_groundPullbackToFrames (U H) (C H).frame
    (U E) (C E).frame H.prestable.projection E.prestable.projection u b₂ (C H).covers (C E).covers
  let pull₀ := actualRankOneSectionRing_groundPullbackToFrames (U F) (C F).frame
    (U D) (C D).frame q D.prestable.projection v b₀ (C F).covers (C D).covers
  let pullA := actualRankOneSectionRing_groundPullbackToFrames (U D) (C D).frame
    (U E) (C E).frame D.prestable.projection E.prestable.projection k c (C D).covers (C E).covers
  have hComp₁ :
      pull₂.comp pull₁ = actualRankOneSectionRing_groundPullbackToFrames (U F) (C F).frame
        (U E) (C E).frame q E.prestable.projection (u ≫ p)
        (d₀.symm ≪≫ (Scheme.Modules.pullback u).mapIso b₁ ≪≫ b₂)
        (C F).covers (C E).covers :=
    actualRankOneSectionRing_groundPullbackToFrames_comp (U F) (C F).frame (U H) (C H).frame
      q H.prestable.projection p b₁ (C F).covers (C H).covers
      (U E) (C E).frame E.prestable.projection u b₂ (C E).covers
  have hComp₂ :
      pullA.comp pull₀ = actualRankOneSectionRing_groundPullbackToFrames (U F) (C F).frame
        (U E) (C E).frame q E.prestable.projection (k ≫ v)
        (d₁.symm ≪≫ (Scheme.Modules.pullback k).mapIso b₀ ≪≫ c)
        (C F).covers (C E).covers :=
    actualRankOneSectionRing_groundPullbackToFrames_comp (U F) (C F).frame (U D) (C D).frame
      q D.prestable.projection v b₀ (C F).covers (C D).covers
      (U E) (C E).frame E.prestable.projection k c (C E).covers
  have hEq : pullA.comp pull₀ = pull₂.comp pull₁ :=
    hComp₂.trans ((actualRankOneSectionRing_groundPullbackToFrames_congr (U F) (C F).frame
      (U E) (C E).frame q E.prestable.projection (C F).covers (C E).covers
      (k ≫ v) (u ≫ p) ha _ _ hCongr).trans hComp₁.symm)
  unfold actualStableLogarithmicFiniteFrameSectionAlgebra_pullback
    actualStableLogarithmicFiniteFrameSectionAlgebra_familyPullback
  exact hEq.symm

end WP.AlgebraicGeometry.MarkedCurves
