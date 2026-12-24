import Papers.WP.Proof.AlgebraicGeometry.ActualNilpotentAffineFibreIso
import Papers.WP.Proof.AlgebraicGeometry.ActualRelativeFibreSpecTransport
import Papers.WP.Proof.AlgebraicGeometry.RelativeResidueFieldPointIdentification

/-! Lift a whole scheme isomorphism from the true closed fibre over a
local ring with nilpotent maximal ideal. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace WP.AlgebraicGeometry

variable {R : Type} [CommRing R] [IsLocalRing R]
private abbrev k := IsLocalRing.ResidueField R
private abbrev r := Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))

set_option maxHeartbeats 1850000 in
-- The actual affine presentations determine all three algebra maps over the same original base.
private theorem actualAffineSchemeMap_isIso_of_nilpotent_closedFibre
    {X Y : Scheme.{0}} [IsAffine X] [IsAffine Y] (f : X ⟶ Y)
    (q : Y ⟶ Spec (CommRingCat.of R)) [Flat (f ≫ q)]
    (hNil : IsNilpotent (IsLocalRing.maximalIdeal R))
    (h : IsIso (actualBaseChangedRelativeMap f q (r (R := R)))) : IsIso f := by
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
  let b := actualBaseChangedRelativeMap_arrowIso f q (r (R := R)) g' p' (r (R := R))
    eB eA (Iso.refl _) ef eq (Category.id_comp _)
  have hgIso : IsIso (actualBaseChangedRelativeMap g' p' (r (R := R))) :=
    (MorphismProperty.arrow_mk_iso_iff (.isomorphisms Scheme) b).mp h
  let c := pullback.congrHom hq' (rfl : r (R := R) = r (R := R))
  have hc : c.hom ≫ actualAffineRelativeBaseChangeMap R A B (k (R := R)) =
      actualBaseChangedRelativeMap g' p' (r (R := R)) := by
    have hf : actualAffineRelativeBaseChangeMap R A B (k (R := R)) ≫
        pullback.fst p' (r (R := R)) = pullback.fst q' (r (R := R)) ≫ g' :=
      pullback.lift_fst _ _ _
    have hs : actualAffineRelativeBaseChangeMap R A B (k (R := R)) ≫
        pullback.snd p' (r (R := R)) = pullback.snd q' (r (R := R)) :=
      pullback.lift_snd _ _ _
    have hcf : c.hom ≫ pullback.fst q' (r (R := R)) = pullback.fst (g' ≫ p') (r (R := R)) := by
      simp [c,pullback.congrHom]
    have hcs : c.hom ≫ pullback.snd q' (r (R := R)) = pullback.snd (g' ≫ p') (r (R := R)) := by
      simp [c,pullback.congrHom]
    apply pullback.hom_ext
    · calc
        _ = c.hom ≫ actualAffineRelativeBaseChangeMap R A B (k (R := R)) ≫
            pullback.fst p' (r (R := R)) := Category.assoc _ _ _
        _ = c.hom ≫ pullback.fst q' (r (R := R)) ≫ g' := congrArg (c.hom ≫ ·) hf
        _ = pullback.fst (g' ≫ p') (r (R := R)) ≫ g' := by rw [← Category.assoc, hcf]
        _ = _ := (actualBaseChangedRelativeMap_fst g' p' (r (R := R))).symm
    · calc
        _ = c.hom ≫ actualAffineRelativeBaseChangeMap R A B (k (R := R)) ≫
            pullback.snd p' (r (R := R)) := Category.assoc _ _ _
        _ = c.hom ≫ pullback.snd q' (r (R := R)) := congrArg (c.hom ≫ ·) hs
        _ = pullback.snd (g' ≫ p') (r (R := R)) := hcs
        _ = _ := (actualBaseChangedRelativeMap_snd g' p' (r (R := R))).symm
  let : IsIso (c.hom ≫ actualAffineRelativeBaseChangeMap R A B (k (R := R))) :=
    hc.symm ▸ hgIso
  have hBase : IsIso (actualAffineRelativeBaseChangeMap R A B (k (R := R))) :=
    IsIso.of_isIso_comp_left c.hom _
  let : IsIso g' := actualAffineRelativeMap_isIso_of_nilpotent_closedFibre hNil hBase
  have hf : f = eB.hom ≫ g' ≫ eA.inv := by
    rw [← Category.assoc, ef, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [hf]
  infer_instance

set_option maxHeartbeats 1500000 in
-- Affine restriction applies to the actual source and target schemes and their true closed fibre.
/-- An affine morphism over a nilpotent local base, with original source
flat over the base, is an isomorphism if its original closed-fibre map is. -/
theorem actualAffineHom_isIso_of_nilpotent_closedFibre
    {X Y : Scheme.{0}} (f : X ⟶ Y) (q : Y ⟶ Spec (CommRingCat.of R))
    [IsAffineHom f] [Flat (f ≫ q)]
    (hNil : IsNilpotent (IsLocalRing.maximalIdeal R))
    (h : IsIso (actualBaseChangedRelativeMap f q (r (R := R)))) : IsIso f := by
  apply IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict
    (P := MorphismProperty.isomorphisms Scheme)
  intro y
  obtain ⟨U,hU,hy,_⟩ := exists_isAffineOpen_mem_and_subset
    (U := (⊤ : Y.Opens)) (show y ∈ (⊤ : Y.Opens) from trivial)
  let fU := f ∣_ U
  let qU := U.ι ≫ q
  let : IsAffine U.toScheme := hU
  let : IsAffine (f ⁻¹ᵁ U).toScheme := IsAffineHom.isAffine_preimage U hU
  let : Flat (fU ≫ qU) := by
    change Flat (fU ≫ U.ι ≫ q)
    rw [morphismRestrict_ι_assoc]
    infer_instance
  have hi := isIso_actualBaseChangedRelativeMap_morphismRestrict f q (r (R := R)) U h
  exact ⟨U,hy,actualAffineSchemeMap_isIso_of_nilpotent_closedFibre fU qU hNil hi⟩

/-- A nilpotent maximal ideal makes the original local spectrum have
a single underlying point. -/
theorem actualSpec_subsingleton_of_nilpotent_maximalIdeal
    (hNil : IsNilpotent (IsLocalRing.maximalIdeal R)) :
    Subsingleton (Spec (CommRingCat.of R)) := by
  obtain ⟨n,hn⟩ := hNil
  have hp (x : PrimeSpectrum R) : x.asIdeal = IsLocalRing.maximalIdeal R := by
    apply le_antisymm (IsLocalRing.le_maximalIdeal x.isPrime.ne_top)
    intro a ha
    have hpow := Ideal.pow_mem_pow ha n
    have hz : a ^ n = 0 := by
      rw [hn] at hpow
      exact hpow
    apply x.isPrime.mem_of_pow_mem n
    rw [hz]
    exact x.asIdeal.zero_mem
  constructor
  intro x y
  exact PrimeSpectrum.ext ((hp x).trans (hp y).symm)

set_option maxHeartbeats 1350000 in
-- The literal closed-field map is compared to the canonical fibre morphism.
private theorem isIso_actualRelativeFibreMap_of_closedPullbackIso
    {X Y : Scheme.{0}} (f : X ⟶ Y) (q : Y ⟶ Spec (CommRingCat.of R))
    (h : IsIso (actualBaseChangedRelativeMap f q (r (R := R)))) :
    IsIso (actualRelativeFibreMap f (rfl : f ≫ q = f ≫ q)
      ((r (R := R)) (IsLocalRing.closedPoint (k (R := R))))) := by
  let w := r (R := R)
  let s := w (IsLocalRing.closedPoint (k (R := R)))
  let : IsClosedImmersion w := IsClosedImmersion.spec_of_surjective _ IsLocalRing.residue_surjective
  let e := asIso (Spec.map (residueFieldPointEquiv w).toCommRingCatIso.hom)
  let b := actualBaseChangedRelativeMap_arrowIso f q w f q
    ((Spec (CommRingCat.of R)).fromSpecResidueField s) (Iso.refl X) (Iso.refl Y) e
    (by simp) (by simp) (residueFieldPointEquiv_comp w)
  have hb : IsIso (actualBaseChangedRelativeMap f q
      ((Spec (CommRingCat.of R)).fromSpecResidueField s)) :=
    (MorphismProperty.arrow_mk_iso_iff (.isomorphisms Scheme) b).mp h
  rw [actualBaseChangedRelativeMap_fromSpecResidueField] at hb
  exact hb

/-- A proper relative morphism with flat original source over a
nilpotent local base is an isomorphism when its true closed fibre is. -/
theorem actualProperRelativeMap_isIso_of_nilpotent_closedFibre
    {X Y : Scheme.{0}} (f : X ⟶ Y) (q : Y ⟶ Spec (CommRingCat.of R))
    [IsProper (f ≫ q)] [IsSeparated q] [Flat (f ≫ q)]
    (hNil : IsNilpotent (IsLocalRing.maximalIdeal R))
    (h : IsIso (actualBaseChangedRelativeMap f q (r (R := R)))) : IsIso f := by
  let : Subsingleton (Spec (CommRingCat.of R)) :=
    actualSpec_subsingleton_of_nilpotent_maximalIdeal hNil
  let s := (r (R := R)) (IsLocalRing.closedPoint (k (R := R)))
  have hs := isIso_actualRelativeFibreMap_of_closedPullbackIso f q h
  let : IsFinite f := actualRelativeMap_isFinite_of_fibreIsos f
    (rfl : f ≫ q = f ≫ q) (fun x => (Subsingleton.elim s x) ▸ hs)
  exact actualAffineHom_isIso_of_nilpotent_closedFibre f q hNil h

end WP.AlgebraicGeometry
