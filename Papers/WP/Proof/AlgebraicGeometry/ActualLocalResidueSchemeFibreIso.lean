import Papers.WP.Proof.AlgebraicGeometry.ActualFinitelyPresentedRelativeClosedFibreIso

/-! Scalar restriction by the local residue homomorphism is the original scheme closed fibre. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory

namespace WP.AlgebraicGeometry

variable (R : Type) [CommRing R] [IsLocalRing R]

private abbrev S := CommRingCat.of R
private abbrev p := IsLocalRing.closedPoint R
private abbrev k := IsLocalRing.ResidueField R

private def schemeResidueIso :
    Spec (CommRingCat.of (k R)) ≅ Spec ((Spec (S R)).residueField (p R)) :=
  asIso (Spec.map ((IsLocalRing.ResidueField.mapEquiv
    (stalkClosedPointIso (S R)).commRingCatIsoToRingEquiv).toCommRingCatIso.hom))

private theorem schemeResidueIso_over :
    (schemeResidueIso R).hom ≫ (Spec (S R)).fromSpecResidueField (p R) =
      Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)) := by
  let e := stalkClosedPointIso (S R)
  let : IsLocalHom e.hom.hom := by
    change IsLocalHom e.commRingCatIsoToRingEquiv.toRingHom
    exact isLocalHom_toRingHom e.commRingCatIsoToRingEquiv
  let eκ := (IsLocalRing.ResidueField.mapEquiv e.commRingCatIsoToRingEquiv).toCommRingCatIso
  have hRing : e.inv ≫ (Spec (S R)).residue (p R) ≫ eκ.hom =
      CommRingCat.ofHom (IsLocalRing.residue R) := by
    ext r
    change IsLocalRing.ResidueField.map e.hom.hom (IsLocalRing.residue _ (e.inv r)) =
      IsLocalRing.residue R r
    rw [IsLocalRing.ResidueField.map_residue]
    exact congrArg (IsLocalRing.residue R) (congrArg (fun f : S R ⟶ S R => f r) e.inv_hom_id)
  change Spec.map eκ.hom ≫ (Spec (S R)).fromSpecResidueField (p R) = _
  calc
    Spec.map eκ.hom ≫ (Spec (S R)).fromSpecResidueField (p R) =
        Spec.map eκ.hom ≫ Spec.map ((Spec (S R)).residue (p R)) ≫ Spec.map e.inv := by
      rw [Scheme.fromSpecResidueField, Spec_stalkClosedPointIso]
    _ = Spec.map (e.inv ≫ (Spec (S R)).residue (p R) ≫ eκ.hom) := by
      rw [Spec.map_comp, Spec.map_comp, Category.assoc]
    _ = _ := congrArg Spec.map hRing

/-- If the original scalar restriction along the local residue map is an isomorphism, then so
is the original relative morphism between its canonical scheme-theoretic closed fibres. -/
theorem actualRelativeFibreMap_isIso_at_closedPoint_of_residueBaseChange
    {X Y : Scheme.{0}} (f : X ⟶ Y) (q : Y ⟶ Spec (S R))
    (h : IsIso (actualBaseChangedRelativeMap f q
      (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))))) :
    IsIso (actualRelativeFibreMap f (rfl : f ≫ q = f ≫ q) (p R)) := by
  rw [← actualBaseChangedRelativeMap_fromSpecResidueField]
  let E := actualBaseChangedRelativeMap_arrowIso f q
    (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))) f q
    ((Spec (S R)).fromSpecResidueField (p R)) (Iso.refl _) (Iso.refl _) (schemeResidueIso R)
    ((Category.id_comp f).trans (Category.comp_id f).symm) (Category.id_comp q)
    (schemeResidueIso_over R)
  exact (MorphismProperty.arrow_mk_iso_iff (.isomorphisms Scheme) E).mp h

end WP.AlgebraicGeometry
