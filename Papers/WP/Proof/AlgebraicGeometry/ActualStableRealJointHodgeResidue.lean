import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteRelativeLineFamilyGenus

/-! On an affine base, the first structure cohomology of a finite model
over the relative line is finite and commutes with passage to residue fields. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial
open WP.Geometry.RelativeP1 WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.ProjectiveH1
open WP.AlgebraicGeometry.CurveGenus
open scoped WP.Geometry.RelativeP1 TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves.Hodge

/-- The affine module of native first cohomology with its original coefficient action. -/
abbrev directImage {R : Type} [CommRing R] {X : Scheme.{0}}
    (p : X ⟶ Spec (CommRingCat.of R)) : ModuleCat R :=
  actualNativeAffineModuleCohomology p (SheafOfModules.unit X.ringCatSheaf) 1

theorem directImage_field {K : Type} [Field K] {X : Scheme.{0}}
    (p : X ⟶ Spec (CommRingCat.of K)) :
    directImage p = nativeStructureCohomology p 1 := rfl

private theorem unit_quasicoherent (Y : Scheme.{0}) :
    (SheafOfModules.unit Y.ringCatSheaf).IsQuasicoherent := by
  let E : SheafOfModules.free (R := Y.ringCatSheaf) PUnit ≅
      SheafOfModules.unit Y.ringCatSheaf :=
    coproductUniqueIso (fun _ : PUnit ↦ SheafOfModules.unit Y.ringCatSheaf)
  exact (SheafOfModules.isQuasicoherent Y.ringCatSheaf).prop_of_iso E inferInstance

variable {K R : Type} [Field K] [CommRing R] {ρ : Polynomial K →+* R} {X : Scheme.{0}}
  (f : X ⟶ Line K R ρ) [IsFinite f]

theorem finite : Module.Finite R (directImage (f ≫ toBase K R ρ)) := by
  let O := SheafOfModules.unit X.ringCatSheaf
  let : O.IsQuasicoherent := unit_quasicoherent X
  let U (_ : PUnit) : X.Opens := ⊤
  have hU : iSup U = ⊤ := by simp [U]
  let F (i : PUnit) : O.over (U i) ≅ SheafOfModules.unit (X.ringCatSheaf.over (U i)) :=
    Iso.refl _
  exact actualFiniteRelativeProjectiveLine_framedModule_nativeH1_finite f O U F hU

/-- The isomorphism is induced by the actual two-open pullback on native cohomology. -/
def residueEquiv (a : PrimeSpectrum R) :
    let k := a.asIdeal.ResidueField
    let y := Spec.map (CommRingCat.ofHom (algebraMap R k))
    (k ⊗[R] directImage (f ≫ toBase K R ρ)) ≃ₗ[k]
      nativeStructureCohomology (pullback.snd (f ≫ toBase K R ρ) y) 1 := by
  let p := f ≫ toBase K R ρ
  let y := Spec.map (CommRingCat.ofHom (algebraMap R a.asIdeal.ResidueField))
  let O := SheafOfModules.unit X.ringCatSheaf
  let : O.IsQuasicoherent := unit_quasicoherent X
  let N := SheafOfModules.unit (pullback p y).ringCatSheaf
  let : N.IsQuasicoherent := unit_quasicoherent _
  let e := WP.Geometry.ModuleHomSheaf.UnitPullback.unitPullbackIso (pullback.fst p y)
  exact actualFiniteRelativeLineResidueNativeH1Equiv f O a N e

theorem fibre (a : PrimeSpectrum R) :
    Module.finrank a.asIdeal.ResidueField
      (a.asIdeal.ResidueField ⊗[R] directImage (f ≫ toBase K R ρ)) =
        actualFamilyResidueGenus (f ≫ toBase K R ρ) a := by
  let g := WP.Geometry.NonzeroProjectiveLine.lineStructureMorphism K
  let : IsProper g := WP.Geometry.ProjectiveLineRigidity.lineStructure_proper K
  let : IsProper (toBase K R ρ) := inferInstanceAs (IsProper (pullback.snd g (basePoint K R ρ)))
  let : IsProper (f ≫ toBase K R ρ) := inferInstance
  exact (residueEquiv f a).finrank_eq.trans (actualFamilyResidueGenus_Spec _ a).symm

end WP.AlgebraicGeometry.MarkedCurves.Hodge
