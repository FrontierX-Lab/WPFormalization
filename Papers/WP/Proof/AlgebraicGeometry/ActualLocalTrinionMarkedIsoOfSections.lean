import Papers.WP.Proof.AlgebraicGeometry.ActualTrinionClosedFibreMorphismIso
import Papers.WP.Proof.AlgebraicGeometry.ActualFinitelyPresentedRelativeClosedFibreIso
import Papers.WP.Proof.AlgebraicGeometry.RelativeResidueFieldPointIdentification

/-! Lifting the actual third marked Cartier sections gives the original
marked isomorphism over every affine local base. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.ComponentStability WP.Geometry.RelativeP1 WP.Geometry.NonzeroProjectiveLine

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R : Type} [CommRing R] [IsLocalRing R]
    (F : PointedRationalStableFamily (Spec (CommRingCat.of R)) 3)
private abbrev k := IsLocalRing.ResidueField R
private abbrev r := Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))
private abbrev A := actualGenusZeroTrinionStableMarkedFamily F
private abbrev B := cartesianStableFamily (A F) (r (R := R))
private abbrev X := (A F).prestable.curve
private abbrev q := (A F).prestable.projection
private abbrev p := (B F).prestable.projection
private abbrev f := pullback.fst (q F) (r (R := R))
private abbrev H := IsPullback.of_hasPullback (q F) (r (R := R))
private abbrev σ := (A F).prestable.marks
private abbrev M := actualSingleMarkDivisorLine (A F) 2
private abbrev N := actualSingleMarkDivisorLine (B F) 2
private abbrev e := actualSingleMarkDivisorLine_baseChangeIso (A F) (r (R := R)) 2

set_option maxHeartbeats 1700000 in
-- Transport the whole original closed fibre along its exact residue scheme isomorphism.
/-- Surjectivity of the genuine closed-fibre Cartier section map yields
an isomorphism of the original family and the relative line fixing all three marks. -/
theorem exists_actualTrinion_markedRelativeLineIso_of_residueSections
    (K : Type) [Field K] (ρ : Polynomial K →+* R)
    (hSurj : Function.Surjective (actualGroundPullbackSection (q F) (p F) (f F) (H F).w
      (M F) (N F) (e F).hom ⊤)) :
    Nonempty (MarkedFamilyIso (q F) (toBase K R ρ) (σ F)
      (originalRelativeMark K (basePoint K R ρ))) := by
  obtain ⟨a,ha,hMarks,hC⟩ :=
    exists_actualTrinion_markedRelativeLineMorphism_closedFibreIso F K ρ hSurj
  let g := toBase K R ρ
  let w := r (R := R)
  let s := w (IsLocalRing.closedPoint (k (R := R)))
  have hs : s = IsLocalRing.closedPoint R := IsLocalRing.comap_closedPoint (IsLocalRing.residue R)
  let : IsClosedImmersion w := IsClosedImmersion.spec_of_surjective _ IsLocalRing.residue_surjective
  let d := asIso (Spec.map (residueFieldPointEquiv w).toCommRingCatIso.hom)
  let b := actualBaseChangedRelativeMap_arrowIso a g w a g
    ((Spec (CommRingCat.of R)).fromSpecResidueField s) (Iso.refl _) (Iso.refl _) d
    (by simp) (by simp) (residueFieldPointEquiv_comp w)
  have hb : IsIso (actualBaseChangedRelativeMap a g
      ((Spec (CommRingCat.of R)).fromSpecResidueField s)) :=
    (MorphismProperty.arrow_mk_iso_iff (.isomorphisms Scheme) b).mp hC
  rw [actualBaseChangedRelativeMap_fromSpecResidueField, hs] at hb
  let : IsProper (a ≫ g) := ha.symm ▸ (A F).prestable.proper
  let : Flat (a ≫ g) := ha.symm ▸ (A F).prestable.flat
  let : LocallyOfFinitePresentation (a ≫ g) := ha.symm ▸ (A F).prestable.lfp
  let : IsProper (lineStructureMorphism K) :=
    WP.Geometry.ProjectiveLineRigidity.lineStructure_proper K
  let : IsProper g := by
    change IsProper (pullback.snd (lineStructureMorphism K) (basePoint K R ρ))
    infer_instance
  let : IsIso a := actualProperRelativeMap_isIso_of_localClosedFibre a g hb
  exact ⟨⟨asIso a,ha,hMarks⟩⟩

end WP.AlgebraicGeometry.MarkedCurves
