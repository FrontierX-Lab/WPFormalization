import Papers.WP.Proof.AlgebraicGeometry.ActualRelativeFibreSpecTransport
import Papers.WP.Proof.AlgebraicGeometry.ActualRelativeFibreFiniteNeighbourhood
import Papers.WP.Proof.AlgebraicGeometry.ActualRelativeFibreIsoOpenNeighbourhood

/-! The original finitely presented relative comparison is an isomorphism
near a proper base fibre on which its actual residue map is an isomorphism. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace WP.AlgebraicGeometry

variable {R : Type} [CommRing R]

set_option maxHeartbeats 2300000 in
-- The actual affine presentations carry the original ground and residue maps.
private theorem actualAffineSchemeMap_exists_restrictIso_of_residueFibreIso
    {X Y : Scheme.{0}} [IsAffine X] [IsAffine Y] (f : X ⟶ Y)
    (q : Y ⟶ Spec (CommRingCat.of R)) [IsFinite f] [Flat (f ≫ q)]
    [LocallyOfFiniteType q] [LocallyOfFinitePresentation (f ≫ q)] (y : Y)
    (h : IsIso (actualRelativeFibreMap f (rfl : f ≫ q = f ≫ q) (q y))) :
    ∃ U : Y.Opens, y ∈ U ∧ IsIso (f ∣_ U) := by
  let A := Γ(Y, ⊤)
  let B := Γ(X, ⊤)
  let eA := Y.isoSpec
  let eB := X.isoSpec
  let g := eB.inv ≫ f ≫ eA.hom
  let p := eA.inv ≫ q
  let α : R →+* A := (Spec.preimage p).hom
  let β : A →+* B := (Spec.preimage g).hom
  let : Algebra R A := α.toAlgebra
  let : Algebra A B := β.toAlgebra
  let : Algebra R B := (β.comp α).toAlgebra
  let : IsScalarTower R A B := IsScalarTower.of_algebraMap_eq' rfl
  let g' := Spec.map (CommRingCat.ofHom (algebraMap A B))
  let p' := Spec.map (CommRingCat.ofHom (algebraMap R A))
  let q' := Spec.map (CommRingCat.ofHom (algebraMap R B))
  have hg : g' = g := Spec.map_preimage g
  have hp : p' = p := Spec.map_preimage p
  have ef : eB.hom ≫ g' = f ≫ eA.hom := by
    rw [hg, show g = eB.inv ≫ f ≫ eA.hom from rfl, Iso.hom_inv_id_assoc]
  have eq : eA.hom ≫ p' = q := by
    rw [hp, show p = eA.inv ≫ q from rfl, Iso.hom_inv_id_assoc]
  have hq' : g' ≫ p' = q' := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    rfl
  have hQ : q' = eB.inv ≫ (f ≫ q) := by
    rw [← hq', hg, hp]
    change (eB.inv ≫ f ≫ eA.hom) ≫ eA.inv ≫ q = _
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
  have hFlat : Flat q' := hQ.symm ▸ inferInstanceAs (Flat (eB.inv ≫ (f ≫ q)))
  let : Module.Flat R B := (HasRingHomProperty.Spec_iff (P := @Flat)).mp hFlat
  have hFin : IsFinite g' := hg.symm ▸ inferInstanceAs (IsFinite (eB.inv ≫ f ≫ eA.hom))
  let : Module.Finite A B := RingHom.finite_algebraMap.mp ((IsFinite.SpecMap_iff _).mp hFin)
  have hP : LocallyOfFiniteType p' := hp.symm ▸ inferInstanceAs (LocallyOfFiniteType (eA.inv ≫ q))
  have hQfp : LocallyOfFinitePresentation q' :=
    hQ.symm ▸ inferInstanceAs (LocallyOfFinitePresentation (eB.inv ≫ (f ≫ q)))
  have hα : α.FiniteType :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp hP
  have hβα : (β.comp α).FinitePresentation := (LocallyOfFinitePresentation.SpecMap_iff _).mp hQfp
  let : Algebra.FinitePresentation A B := RingHom.FinitePresentation.of_comp_finiteType α hβα hα
  let : Module.FinitePresentation A B :=
    Module.FinitePresentation.of_finite_of_finitePresentation A B
  let x : PrimeSpectrum A := eA.hom y
  let s : PrimeSpectrum R := q y
  have hx : x.comap (algebraMap R A) = s :=
    congrArg (fun g : Y ⟶ Spec (CommRingCat.of R) => g y) eq
  let K := s.asIdeal.ResidueField
  let u := Spec.map (CommRingCat.ofHom (algebraMap R K))
  let w := (Spec (CommRingCat.of R)).fromSpecResidueField s
  let c₀ := asIso (Spec.map (Scheme.Spec.residueFieldIso (CommRingCat.of R) s).inv)
  have hc₀ : c₀.hom ≫ u = w :=
    Scheme.Spec.map_residueFieldIso_inv_eq_fromSpecResidueField (CommRingCat.of R) s
  let b := actualBaseChangedRelativeMap_arrowIso f q w g' p' u eB eA c₀ ef eq hc₀
  have hgIso : IsIso (actualBaseChangedRelativeMap g' p' u) :=
    (MorphismProperty.arrow_mk_iso_iff (.isomorphisms Scheme) b).mp h
  let c := pullback.congrHom hq' (rfl : u = u)
  have hc : c.hom ≫ actualAffineRelativeBaseChangeMap R A B K =
      actualBaseChangedRelativeMap g' p' u := by
    have hf : actualAffineRelativeBaseChangeMap R A B K ≫
        pullback.fst p' u = pullback.fst q' u ≫ g' :=
      pullback.lift_fst _ _ _
    have hs : actualAffineRelativeBaseChangeMap R A B K ≫
        pullback.snd p' u = pullback.snd q' u :=
      pullback.lift_snd _ _ _
    have hcf : c.hom ≫ pullback.fst q' u = pullback.fst (g' ≫ p') u := by
      simp [c,pullback.congrHom]
    have hcs : c.hom ≫ pullback.snd q' u = pullback.snd (g' ≫ p') u := by
      simp [c,pullback.congrHom]
    apply pullback.hom_ext
    · calc
        _ = c.hom ≫ actualAffineRelativeBaseChangeMap R A B K ≫
            pullback.fst p' u := Category.assoc _ _ _
        _ = c.hom ≫ pullback.fst q' u ≫ g' := congrArg (c.hom ≫ ·) hf
        _ = pullback.fst (g' ≫ p') u ≫ g' := by rw [← Category.assoc, hcf]
        _ = _ := (actualBaseChangedRelativeMap_fst g' p' u).symm
    · calc
        _ = c.hom ≫ actualAffineRelativeBaseChangeMap R A B K ≫
            pullback.snd p' u := Category.assoc _ _ _
        _ = c.hom ≫ pullback.snd q' u := congrArg (c.hom ≫ ·) hs
        _ = pullback.snd (g' ≫ p') u := hcs
        _ = _ := (actualBaseChangedRelativeMap_snd g' p' u).symm
  let : IsIso (c.hom ≫ actualAffineRelativeBaseChangeMap R A B K) :=
    hc.symm ▸ hgIso
  have hBase : IsIso (actualAffineRelativeBaseChangeMap R A B K) :=
    IsIso.of_isIso_comp_left c.hom _
  have hxIso : IsIso (actualAffineRelativeBaseChangeMap R A B
      (x.comap (algebraMap R A)).asIdeal.ResidueField) := by
    rw [hx]
    exact hBase
  obtain ⟨U,hU,hIso⟩ := actualAffineRelativeMap_exists_restrictIso_of_residueFibreIso x hxIso
  let i := U.ι ≫ eA.inv
  have hi : IsOpenImmersion i := inferInstance
  let bL := asIso (pullback.map f i g' U.ι eB.hom (𝟙 _) eA.hom
    (by simpa using ef.symm) (by simp [i]))
  let bR : Arrow.mk (pullback.snd f i) ≅ Arrow.mk (pullback.snd g' U.ι) :=
    Arrow.isoMk bL (Iso.refl _) (by simp [bL,pullback.map])
  have hChart : IsIso (pullback.snd g' U.ι) := by
    let : IsIso (g' ∣_ U) := hIso
    rw [← pullbackRestrictIsoRestrict_hom_morphismRestrict]
    infer_instance
  refine ⟨i.opensRange, ⟨⟨x,hU⟩, ?_⟩, ?_⟩
  · change eA.inv (eA.hom y) = y
    exact congrArg (fun m : Y ⟶ Y => m y) eA.hom_inv_id
  · exact (MorphismProperty.arrow_mk_iso_iff (.isomorphisms Scheme)
      (morphismRestrictOpensRange f i ≪≫ bR)).mpr hChart

private def restrictTop_arrowIso {X Y : Scheme.{0}} (f : X ⟶ Y) :
    Arrow.mk (f ∣_ (⊤ : Y.Opens)) ≅ Arrow.mk f := by
  let eX : (f ⁻¹ᵁ (⊤ : Y.Opens)).toScheme ≅ X := X.topIso
  exact Arrow.isoMk eX Y.topIso (morphismRestrict_ι f _).symm

set_option maxHeartbeats 1500000 in
-- The finite restriction and principal isomorphism charts are made on the original schemes.
/-- Over an affine local base the proper original map with flat, finitely
presented source is an isomorphism once its whole actual closed fibre is. -/
theorem actualProperRelativeMap_isIso_of_localClosedFibre [IsLocalRing R]
    {X Y : Scheme.{0}} (f : X ⟶ Y) (q : Y ⟶ Spec (CommRingCat.of R))
    [IsProper (f ≫ q)] [IsProper q] [Flat (f ≫ q)]
    [LocallyOfFinitePresentation (f ≫ q)]
    (h : IsIso (actualRelativeFibreMap f (rfl : f ≫ q = f ≫ q)
      (IsLocalRing.closedPoint R))) : IsIso f := by
  let s := IsLocalRing.closedPoint R
  obtain ⟨V,hV,hFin⟩ := exists_isFinite_near_actual_relativeFibre_of_iso f q s h
  have hV' : V = ⊤ := IsLocalRing.closed_point_mem_iff.mp hV
  rw [hV', Scheme.Hom.preimage_top] at hFin
  let : IsFinite f := (MorphismProperty.arrow_mk_iso_iff @IsFinite
    (restrictTop_arrowIso f)).mp hFin
  have hNear (y : Y) (hy : y ∈ Set.range (q.fiberι s)) :
      ∃ W : Y.Opens, y ∈ W ∧ IsIso (f ∣_ W) := by
    obtain ⟨U,hU,hyU,_⟩ := exists_isAffineOpen_mem_and_subset
      (U := (⊤ : Y.Opens)) (show y ∈ (⊤ : Y.Opens) from trivial)
    let fU := f ∣_ U
    let qU := U.ι ≫ q
    let yU : U := ⟨y,hyU⟩
    let : IsAffine U.toScheme := hU
    let : IsAffine (f ⁻¹ᵁ U).toScheme := IsAffineHom.isAffine_preimage U hU
    let : Flat (fU ≫ qU) := by
      change Flat (fU ≫ U.ι ≫ q)
      rw [morphismRestrict_ι_assoc]
      infer_instance
    let : LocallyOfFinitePresentation (fU ≫ qU) := by
      change LocallyOfFinitePresentation (fU ≫ U.ι ≫ q)
      rw [morphismRestrict_ι_assoc]
      infer_instance
    have hys : qU yU = s := by
      rw [q.range_fiberι] at hy
      exact hy
    have hfib : IsIso (actualRelativeFibreMap fU (rfl : fU ≫ qU = fU ≫ qU) s) := by
      rw [← actualBaseChangedRelativeMap_fromSpecResidueField]
      exact isIso_actualBaseChangedRelativeMap_morphismRestrict f q
        ((Spec (CommRingCat.of R)).fromSpecResidueField s) U h
    obtain ⟨W,hyW,hW⟩ := actualAffineSchemeMap_exists_restrictIso_of_residueFibreIso fU qU yU
      (hys.symm ▸ hfib)
    exact ⟨U.ι ''ᵁ W, ⟨yU,hyW,rfl⟩,
      (MorphismProperty.arrow_mk_iso_iff (.isomorphisms Scheme)
        (morphismRestrictRestrict f U W)).mp hW⟩
  obtain ⟨W,hW,hIso⟩ := exists_isIso_near_actual_relativeFibre_of_targetOpens f q s hNear
  have hW' : W = ⊤ := IsLocalRing.closed_point_mem_iff.mp hW
  rw [hW', Scheme.Hom.preimage_top] at hIso
  exact (MorphismProperty.arrow_mk_iso_iff (.isomorphisms Scheme)
    (restrictTop_arrowIso f)).mp hIso

set_option maxHeartbeats 1500000 in
-- Every affine target restriction is finite, and its original residue scheme is the same fibre.
/-- The original proper comparison with flat finitely presented source
is an isomorphism if all its actual relative residue maps are isomorphisms. -/
theorem actualProperRelativeMap_isIso_of_fibreIsos
    {X Y : Scheme.{0}} (f : X ⟶ Y) (q : Y ⟶ Spec (CommRingCat.of R))
    [IsProper (f ≫ q)] [IsProper q] [Flat (f ≫ q)] [LocallyOfFinitePresentation (f ≫ q)]
    (h : ∀ s, IsIso (actualRelativeFibreMap f (rfl : f ≫ q = f ≫ q) s)) : IsIso f := by
  let : IsFinite f := actualRelativeMap_isFinite_of_fibreIsos f rfl h
  apply IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict (P := .isomorphisms Scheme)
  intro y
  obtain ⟨U,hU,hyU,_⟩ := exists_isAffineOpen_mem_and_subset
    (U := (⊤ : Y.Opens)) (show y ∈ (⊤ : Y.Opens) from trivial)
  let fU := f ∣_ U
  let qU := U.ι ≫ q
  let yU : U := ⟨y,hyU⟩
  let : IsAffine U.toScheme := hU
  let : IsAffine (f ⁻¹ᵁ U).toScheme := IsAffineHom.isAffine_preimage U hU
  let : Flat (fU ≫ qU) := by
    change Flat (fU ≫ U.ι ≫ q)
    rw [morphismRestrict_ι_assoc]
    infer_instance
  let : LocallyOfFinitePresentation (fU ≫ qU) := by
    change LocallyOfFinitePresentation (fU ≫ U.ι ≫ q)
    rw [morphismRestrict_ι_assoc]
    infer_instance
  have hfib : IsIso (actualRelativeFibreMap fU (rfl : fU ≫ qU = fU ≫ qU) (qU yU)) := by
    rw [← actualBaseChangedRelativeMap_fromSpecResidueField]
    exact isIso_actualBaseChangedRelativeMap_morphismRestrict f q
      ((Spec (CommRingCat.of R)).fromSpecResidueField (q y)) U (h (q y))
  obtain ⟨W,hyW,hW⟩ := actualAffineSchemeMap_exists_restrictIso_of_residueFibreIso fU qU yU hfib
  exact ⟨U.ι ''ᵁ W, ⟨yU,hyW,rfl⟩,
    (MorphismProperty.arrow_mk_iso_iff (.isomorphisms Scheme)
      (morphismRestrictRestrict f U W)).mp hW⟩

end WP.AlgebraicGeometry
