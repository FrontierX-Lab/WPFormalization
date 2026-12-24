import Papers.WP.Proof.AlgebraicGeometry.ActualPolynomialChartScalarMorphism
import Papers.WP.Proof.AlgebraicGeometry.ActualScalarGluedAtlas
import Papers.WP.Proof.Geometry.Node.ProjectiveLineSchemeThreePointRigidity
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.AlgebraicGeometry.Morphisms.Immersion

/-! A polynomial affine space over the actual coefficient ring embeds
as an open in a proper scheme, by iterating actual projective lines. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.RelativeP1 WP.Geometry.NonzeroProjectiveLine WP.Geometry.ProjectiveLineRigidity
open WP.Geometry.GroundSections
open scoped WP.Geometry.RelativeP1

namespace WP.AlgebraicGeometry.MarkedCurves

variable (K R : Type) [Field K] [CommRing R] [Algebra K R]

private abbrev coefficientSpec {A : Type} [CommRing A] [Algebra R A] :=
  Spec.map (CommRingCat.ofHom (algebraMap R A))

private def algebraIsoSpec {A B : Type} [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] (e : A ≃ₐ[R] B) :
    Spec (CommRingCat.of A) ≅ Spec (CommRingCat.of B) :=
  Scheme.Spec.mapIso e.symm.toRingEquiv.toCommRingCatIso.op

private theorem algebraIsoSpec_base {A B : Type} [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] (e : A ≃ₐ[R] B) :
    (algebraIsoSpec R e).hom ≫ coefficientSpec R (A := B) = coefficientSpec R (A := A) := by
  change Spec.map (CommRingCat.ofHom e.symm.toRingHom) ≫
    Spec.map (CommRingCat.ofHom (algebraMap R B)) = _
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  exact e.symm.commutes

private abbrev ρ := (algebraMap K R).comp (Polynomial.evalRingHom (0 : K))
private abbrev L := toBase K R (ρ K R)

private theorem relativeLineProper : IsProper (L K R) := by
  have _ : IsProper (lineStructureMorphism K) := lineStructure_proper K
  exact inferInstanceAs (IsProper (pullback.snd (lineStructureMorphism K)
    (basePoint K R (ρ K R))))

include K

/-- The original polynomial affine space is an actual open subscheme of
a proper scheme over its original coefficient ring. -/
theorem exists_actualPolynomialAffineSpace_properAmbient (n : ℕ) :
    ∃ (Y : Scheme.{0}) (p : Y ⟶ Spec (CommRingCat.of R))
      (j : Spec (CommRingCat.of (MvPolynomial (Fin n) R)) ⟶ Y),
      IsProper p ∧ IsOpenImmersion j ∧ j ≫ p = coefficientSpec R := by
  induction n with
  | zero =>
    let e := MvPolynomial.isEmptyAlgEquiv R (Fin 0)
    exact ⟨_, 𝟙 _, (algebraIsoSpec R e).hom, inferInstance, inferInstance, by
      have h : coefficientSpec R (A := R) = 𝟙 _ := Scheme.Spec.map_id _
      rw [← h]
      exact algebraIsoSpec_base R e⟩
  | succ n hn =>
    obtain ⟨Y, p, j, hp, hj, h⟩ := hn
    let A := MvPolynomial (Fin n) R
    let φ : R →+* A := algebraMap R A
    let r := Spec.map (CommRingCat.ofHom φ)
    let s := L K R
    let w := actualScalarChartMap s p r j h
    let z := polynomialChart K A (φ.comp (ρ K R)) false ≫
      (actualRelativeLine_affineBaseChangeIso (ρ K R) φ).inv
    have _ : IsOpenImmersion w := MorphismProperty.of_isPullback
      (actualScalarChartMap_isPullback s p r j h).flip hj
    have _ : IsProper s := relativeLineProper K R
    let e := algebraIsoSpec R (MvPolynomial.finSuccEquiv R n)
    refine ⟨pullback s p, pullback.fst s p ≫ s, e.hom ≫ z ≫ w, inferInstance,
      inferInstance, ?_⟩
    rw [Category.assoc, Category.assoc, actualScalarChartMap_fst_assoc,
      pullback.condition, ← Category.assoc z]
    change e.hom ≫ (polynomialChart K A (φ.comp (ρ K R)) false ≫
      (actualRelativeLine_affineBaseChangeIso (ρ K R) φ).inv) ≫ pullback.snd s r ≫ r = _
    rw [Category.assoc, actualRelativeLine_affineBaseChangeIso_inv_over_assoc,
      WP.Geometry.RelativeP1.polynomialChart_ground_assoc, ← Category.assoc]
    have hb : Spec.map (CommRingCat.ofHom (algebraMap A (Polynomial A))) ≫
        r = coefficientSpec R (A := Polynomial A) := by
      change Spec.map (CommRingCat.ofHom (algebraMap A (Polynomial A))) ≫
        Spec.map (CommRingCat.ofHom φ) =
        Spec.map (CommRingCat.ofHom (algebraMap R (Polynomial A)))
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
      rfl
    rw [Category.assoc, hb]
    exact algebraIsoSpec_base R (MvPolynomial.finSuccEquiv R n)

omit K [Field K] [Algebra K R] in
private theorem affineGround_comp_Spec {X : Scheme.{0}} [IsAffine X]
    (g : X ⟶ Spec (CommRingCat.of R)) : X.isoSpec.hom ≫ Spec.map (constants g) = g := by
  rw [constants, Spec.map_comp, ← Category.assoc, Scheme.isoSpec_hom_naturality,
    Category.assoc]
  change g ≫ (Spec (CommRingCat.of R)).toSpecΓ ≫
    Spec.map (Scheme.ΓSpecIso (CommRingCat.of R)).inv = g
  rw [toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]

/-- A finite-type affine chart over an affine field-algebra base admits
an immersion into a proper scheme over that same affine base. -/
theorem exists_actualAffineFiniteType_properAmbient {X : Scheme.{0}}
    (g : X ⟶ Spec (CommRingCat.of R)) [IsAffine X] [LocallyOfFiniteType g] :
    ∃ (Y : Scheme.{0}) (p : Y ⟶ Spec (CommRingCat.of R)) (j : X ⟶ Y),
      IsProper p ∧ IsImmersion j ∧ j ≫ p = g := by
  let A := Γ(X, ⊤)
  let _ : Algebra R A := groundAlgebra g
  let k := Spec.map (constants g)
  have hK : LocallyOfFiniteType (X.isoSpec.hom ≫ k) := by
    rw [affineGround_comp_Spec]
    infer_instance
  have hk := (MorphismProperty.cancel_left_of_respectsIso @LocallyOfFiniteType
    X.isoSpec.hom k).mp hK
  have _ : Algebra.FiniteType R A :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp hk
  obtain ⟨n, φ, hφ⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp
    (inferInstance : Algebra.FiniteType R A)
  obtain ⟨Y, p, j, hp, hj, h⟩ := exists_actualPolynomialAffineSpace_properAmbient K R n
  let m := Spec.map (CommRingCat.ofHom φ.toRingHom)
  have _ : IsClosedImmersion m := IsClosedImmersion.spec_of_surjective _ hφ
  refine ⟨Y, p, X.isoSpec.hom ≫ m ≫ j, hp, inferInstance, ?_⟩
  rw [Category.assoc, Category.assoc, h, ← Category.assoc]
  have hm : m ≫ coefficientSpec R = k := by
    change Spec.map (CommRingCat.ofHom φ.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap R (MvPolynomial (Fin n) R))) = Spec.map (constants g)
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 1
    apply CommRingCat.hom_ext
    apply RingHom.ext
    exact φ.commutes
  rw [Category.assoc, hm]
  exact affineGround_comp_Spec R g

/-- Taking the actual schematic closure makes the finite-type affine
chart an open in a proper scheme over its original base. -/
theorem exists_actualAffineFiniteType_openProperAmbient {X : Scheme.{0}}
    (g : X ⟶ Spec (CommRingCat.of R)) [IsAffine X] [LocallyOfFiniteType g] :
    ∃ (Y : Scheme.{0}) (p : Y ⟶ Spec (CommRingCat.of R)) (j : X ⟶ Y),
      IsProper p ∧ IsOpenImmersion j ∧ j ≫ p = g := by
  obtain ⟨Y, p, j, hp, hj, h⟩ := exists_actualAffineFiniteType_properAmbient K R g
  have _ : QuasiSeparatedSpace Y := quasiSeparatedSpace_of_quasiSeparated p
  have _ : QuasiCompact j := inferInstance
  exact ⟨j.image, j.imageι ≫ p, j.toImage, inferInstance, inferInstance, by
    rw [Scheme.Hom.toImage_imageι_assoc, h]⟩

end WP.AlgebraicGeometry.MarkedCurves
