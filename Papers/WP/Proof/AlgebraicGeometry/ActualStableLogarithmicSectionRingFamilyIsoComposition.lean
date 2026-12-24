import Papers.WP.Proof.AlgebraicGeometry.ActualRankOneSectionRingGroundPullback
import Papers.WP.Proof.AlgebraicGeometry.ActualStableLogarithmicSectionRingFamilyIso
import Papers.WP.Proof.AlgebraicGeometry.ActualStableLogarithmicFamilyIsoComposition

/-! The actual original finite-frame section algebras compose along
exact isomorphisms of stable marked families. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves

private abbrev C {R : Type} [CommRing R] [IsLocallyNoetherian (Spec (CommRingCat.of R))]
    {g n : ℕ} (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n) :=
  actualStableLogarithmicFiniteFrames F

private abbrev U {R : Type} [CommRing R] [IsLocallyNoetherian (Spec (CommRingCat.of R))]
    {g n : ℕ} (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n) (i : Fin (C F).size) :=
  ((C F).opens i).val

section FamilyIso

variable {R : Type} [CommRing R] [IsLocallyNoetherian (Spec (CommRingCat.of R))]
  {g n : ℕ} {F H J : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n}
  (a : MarkedFamilyIso H.prestable.projection F.prestable.projection
    H.prestable.marks F.prestable.marks)
  (b : MarkedFamilyIso J.prestable.projection H.prestable.projection
    J.prestable.marks H.prestable.marks)


/-- The exact original affine section-ring map induced by a stable marked family isomorphism. -/
def actualStableLogarithmicFiniteFrameSectionAlgebra_familyPullback :
    actualStableLogarithmicFiniteFrameSectionAlgebra (R := R) F →+*
      actualStableLogarithmicFiniteFrameSectionAlgebra (R := R) H :=
  actualRankOneSectionRing_groundPullbackToFrames (U F) (C F).frame (U H) (C H).frame
    F.prestable.projection H.prestable.projection a.iso.hom
    (actualStableCanonicalLogarithmicLine_familyIso (H := H) (F₀ := F) a) (C F).covers (C H).covers


/-- The actual stable family section-ring maps compose in their original finite frames. -/
theorem actualStableLogarithmicFiniteFrameSectionAlgebra_familyPullback_comp :
    (actualStableLogarithmicFiniteFrameSectionAlgebra_familyPullback
      (R := R) (F := H) (H := J) b).comp
        (actualStableLogarithmicFiniteFrameSectionAlgebra_familyPullback
          (R := R) (F := F) (H := H) a) =
      actualStableLogarithmicFiniteFrameSectionAlgebra_familyPullback
        (R := R) (F := F) (H := J) (b.trans a) := by
  let M := actualStableCanonicalLogarithmicLine F
  let m₁ := actualStableCanonicalLogarithmicLine_familyIso (H := H) (F₀ := F) a
  let m₂ := actualStableCanonicalLogarithmicLine_familyIso (H := J) (F₀ := H) b
  let m₀ := actualStableCanonicalLogarithmicLine_familyIso (H := J) (F₀ := F) (b.trans a)
  let α := (Scheme.Modules.pullbackComp b.iso.hom a.iso.hom).app M
  have hLine : α.symm ≪≫ (Scheme.Modules.pullback b.iso.hom).mapIso m₁ ≪≫ m₂ = m₀ :=
    (congrArg (α.symm ≪≫ ·)
      (actualStableCanonicalLogarithmicLine_familyIso_comp (R := R)
        (F := F) (H := H) (J := J) a b)).trans
        (Iso.symm_self_id_assoc _ _)
  have hRing := actualRankOneSectionRing_groundPullbackToFrames_comp (U F) (C F).frame
    (U H) (C H).frame F.prestable.projection H.prestable.projection a.iso.hom
    m₁ (C F).covers (C H).covers (U J) (C J).frame J.prestable.projection b.iso.hom m₂ (C J).covers
  unfold actualStableLogarithmicFiniteFrameSectionAlgebra_familyPullback
  exact hRing.trans (congrArg (fun v => actualRankOneSectionRing_groundPullbackToFrames
    (U F) (C F).frame (U J) (C J).frame F.prestable.projection J.prestable.projection
    (b.iso.hom ≫ a.iso.hom) v (C F).covers (C J).covers) hLine)

/-- The actual marked-family ring pullback is the underlying ring map of
the original stable logarithmic algebra equivalence. -/
theorem actualStableLogarithmicFiniteFrameSectionAlgebra_familyIso_toRingHom :
    (actualStableLogarithmicFiniteFrameSectionAlgebra_familyIso (R := R)
        (F := F) (H := H) a).toRingEquiv.toRingHom =
      actualStableLogarithmicFiniteFrameSectionAlgebra_familyPullback (R := R)
        (F := F) (H := H) a := by
  unfold actualStableLogarithmicFiniteFrameSectionAlgebra_familyIso
    actualStableLogarithmicFiniteFrameSectionAlgebra_familyPullback
  exact actualRankOneSectionRing_groundIsoOfTotalIso_toRingHom
    (U F) (C F).frame (U H) (C H).frame F.prestable.projection a.iso.hom
    (actualStableCanonicalLogarithmicLine_familyIso (H := H) (F₀ := F) a)
    (C F).covers (C H).covers H.prestable.projection a.hom_over

/-- The original marked-family ring pullback fixes the actual affine scalars. -/
theorem actualStableLogarithmicFiniteFrameSectionAlgebra_familyPullback_commutes (r : R) :
    actualStableLogarithmicFiniteFrameSectionAlgebra_familyPullback (R := R)
        (F := F) (H := H) a (algebraMap R (actualStableLogarithmicFiniteFrameSectionAlgebra F) r) =
      algebraMap R (actualStableLogarithmicFiniteFrameSectionAlgebra H) r := by
  rw [← actualStableLogarithmicFiniteFrameSectionAlgebra_familyIso_toRingHom a]
  exact (actualStableLogarithmicFiniteFrameSectionAlgebra_familyIso (R := R)
    (F := F) (H := H) a).commutes r


end FamilyIso

end WP.AlgebraicGeometry.MarkedCurves
