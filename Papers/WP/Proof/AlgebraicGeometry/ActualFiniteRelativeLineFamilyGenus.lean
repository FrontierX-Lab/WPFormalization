import Papers.WP.Proof.AlgebraicGeometry.ActualFamilyResidueGenusDescent
import Papers.WP.Proof.AlgebraicGeometry.ActualRelativeLineNativeH1ResidueRank

/-! The relative-line residue calculation reads the genus of the original
scheme-theoretic fibres at affine points, with their original fields. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial Topology
open WP.Geometry.RelativeP1 WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves

/-- For an affine base, the original native residue genus agrees with the
calculation over the ideal's original field of fractions of its quotient. -/
theorem actualFamilyResidueGenus_Spec {R : Type} [CommRing R] {X : Scheme.{0}}
    (p : X ⟶ Spec (CommRingCat.of R)) [IsProper p] (a : PrimeSpectrum R) :
    let k := a.asIdeal.ResidueField
    let y := Spec.map (CommRingCat.ofHom (algebraMap R k))
    actualFamilyResidueGenus p a =
      Module.finrank k (nativeStructureCohomology (pullback.snd p y) 1) := by
  let k := a.asIdeal.ResidueField
  let l := (Spec (CommRingCat.of R)).residueField a
  let y := Spec.map (CommRingCat.ofHom (algebraMap R k))
  let : Algebra k l := (Scheme.Spec.residueFieldIso (CommRingCat.of R) a).inv.hom.toAlgebra
  have h := (actualProperFibreGenusData_fieldChange (L := l) p y).2
  change Module.finrank l (nativeStructureCohomology (pullback.snd p
    (Spec.map (Scheme.Spec.residueFieldIso (CommRingCat.of R) a).inv ≫ y)) 1) = _ at h
  rw [Scheme.Spec.map_residueFieldIso_inv_eq_fromSpecResidueField] at h
  exact h

/-- The native arithmetic genus level on a finite model over the original
relative line is constructible on its noetherian affine ground. -/
theorem isConstructible_actualFiniteRelativeLineFamilyGenus {K R : Type} [Field K]
    [CommRing R] [IsNoetherianRing R] {ρ : Polynomial K →+* R} {X : Scheme.{0}}
    (f : X ⟶ Line K R ρ) [IsFinite f] (n : ℕ) :
    IsConstructible {a : Spec (CommRingCat.of R) |
      actualFamilyResidueGenus (f ≫ toBase K R ρ) a = n} := by
  let g := WP.Geometry.NonzeroProjectiveLine.lineStructureMorphism K
  let : IsProper g := WP.Geometry.ProjectiveLineRigidity.lineStructure_proper K
  let : IsProper (toBase K R ρ) := inferInstanceAs (IsProper (pullback.snd g (basePoint K R ρ)))
  let : IsProper (f ≫ toBase K R ρ) := inferInstance
  let p := f ≫ toBase K R ρ
  let C : Set (PrimeSpectrum R) := {a | Module.finrank a.asIdeal.ResidueField
    (nativeStructureCohomology (pullback.snd p
      (Spec.map (CommRingCat.ofHom (algebraMap R a.asIdeal.ResidueField)))) 1) = n}
  change IsConstructible ({a : PrimeSpectrum R | actualFamilyResidueGenus p a = n})
  have h : {a : PrimeSpectrum R | actualFamilyResidueGenus p a = n} = C := by
    apply Set.ext
    intro a
    exact Iff.of_eq (congrArg (fun k : ℕ ↦ k = n) (actualFamilyResidueGenus_Spec p a))
  rw [h]
  exact isConstructible_actualFiniteRelativeLineResidue_genus f n

end WP.AlgebraicGeometry.MarkedCurves
