import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteModuleResidueRank
import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteRelativeProjectiveLineNativeH1
import Papers.WP.Proof.AlgebraicGeometry.ActualGroundModuleTwoOpenCechCokernelBaseChange
import Papers.WP.Proof.Geometry.ModuleHomUnitPullback

/-! Dimensions of actual native H¹ on residue fibres of finite relative-line
models are constructible, with their original cohomological coefficient action. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial Topology
open WP.Geometry.RelativeP1 WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.ProjectiveH1
open WP.AlgebraicGeometry.CurveGenus
open scoped WP.Geometry.RelativeP1 TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K R : Type} [Field K] [CommRing R] {ρ : Polynomial K →+* R} {X : Scheme.{0}}
  (f : X ⟶ Line K R ρ) [IsFinite f] (M : X.Modules) [M.IsQuasicoherent]

private abbrev q := f ≫ toBase K R ρ
private abbrev U (i : Bool) := f ⁻¹ᵁ (polynomialChart K R ρ i).opensRange

private abbrev residueBase (a : PrimeSpectrum R) :=
  Spec.map (CommRingCat.ofHom (algebraMap R a.asIdeal.ResidueField))

omit [IsFinite f] in
private theorem originalFiniteLineChartCover : iSup (U f) = ⊤ :=
  f.iSup_preimage_eq_top (twoChartCover K R ρ).iSup_opensRange

private theorem originalFiniteLineChartAffine (i : Bool) : IsAffineOpen (U f i) :=
  (isAffineOpen_opensRange (polynomialChart K R ρ i)).preimage f

private theorem originalFiniteLineOverlapAffine : IsAffineOpen (U f false ⊓ U f true) := by
  change IsAffineOpen
    (f ⁻¹ᵁ (polynomialChart K R ρ false).opensRange ⊓ f ⁻¹ᵁ (polynomialChart K R ρ true).opensRange)
  rw [← f.preimage_inf, ← laurentOverlap_range]
  exact (isAffineOpen_opensRange (laurentOverlap ρ)).preimage f

/-- First cohomology on the actual residue pullback of a finite relative-line
source is the corresponding tensor product of its original native cohomology. -/
def actualFiniteRelativeLineResidueNativeH1Equiv (a : PrimeSpectrum R)
    (N : (pullback (q f) (residueBase a)).Modules) [N.IsQuasicoherent]
    (e : (Scheme.Modules.pullback (pullback.fst (q f) (residueBase a))).obj M ≅ N) :
    (a.asIdeal.ResidueField ⊗[R] actualNativeAffineModuleCohomology (q f) M 1)
      ≃ₗ[a.asIdeal.ResidueField]
      actualNativeAffineModuleCohomology (pullback.snd (q f) (residueBase a)) N 1 :=
  actualGroundPullbackTwoOpenNativeH1Equiv (IsPullback.of_hasPullback (q f) (residueBase a))
    M N e.hom (U f) (originalFiniteLineChartCover f) (originalFiniteLineChartAffine f)
    (originalFiniteLineOverlapAffine f)

/-- On the literal residue fibres, the native H¹ ranks of the actual framed
line take each prescribed value on a constructible locus. -/
theorem isConstructible_actualFiniteRelativeLineResidueNativeH1_finrank [IsNoetherianRing R]
    {ι : Type} (O : ι → X.Opens)
    (F : ∀ i, M.over (O i) ≅ SheafOfModules.unit (X.ringCatSheaf.over (O i)))
    (hO : iSup O = ⊤) (N : ∀ a : PrimeSpectrum R, (pullback (q f) (residueBase a)).Modules)
    [∀ a, (N a).IsQuasicoherent]
    (e : ∀ a, (Scheme.Modules.pullback (pullback.fst (q f) (residueBase a))).obj M ≅ N a)
    (n : ℕ) :
    IsConstructible {a : PrimeSpectrum R | Module.finrank a.asIdeal.ResidueField
      (actualNativeAffineModuleCohomology (pullback.snd (q f) (residueBase a)) (N a) 1) = n} := by
  let H := actualNativeAffineModuleCohomology (q f) M 1
  let : Module.Finite R H :=
    actualFiniteRelativeProjectiveLine_framedModule_nativeH1_finite f M O F hO
  convert isConstructible_actualFiniteModuleResidueRank_eq R H n using 1
  ext a
  have h := (actualFiniteRelativeLineResidueNativeH1Equiv f M a (N a) (e a)).finrank_eq
  change _ = n ↔ Module.finrank a.asIdeal.ResidueField (a.asIdeal.ResidueField ⊗[R] H) = n
  rw [h]

private theorem structureUnit_quasicoherent (Y : Scheme.{0}) :
    (SheafOfModules.unit Y.ringCatSheaf).IsQuasicoherent := by
  let E : SheafOfModules.free (R := Y.ringCatSheaf) PUnit ≅
      SheafOfModules.unit Y.ringCatSheaf :=
    coproductUniqueIso (fun _ : PUnit ↦ SheafOfModules.unit Y.ringCatSheaf)
  exact (SheafOfModules.isQuasicoherent Y.ringCatSheaf).prop_of_iso E inferInstance

/-- In particular, arithmetic genus computed from the original structure
cohomology is constructible on the actual finite relative-line model. -/
theorem isConstructible_actualFiniteRelativeLineResidue_genus [IsNoetherianRing R] (n : ℕ) :
    IsConstructible {a : PrimeSpectrum R | Module.finrank a.asIdeal.ResidueField
      (nativeStructureCohomology (pullback.snd (q f) (residueBase a)) 1) = n} := by
  let O := SheafOfModules.unit X.ringCatSheaf
  let : O.IsQuasicoherent := structureUnit_quasicoherent X
  let N (a : PrimeSpectrum R) :=
    SheafOfModules.unit (pullback (q f) (residueBase a)).ringCatSheaf
  let _ (a : PrimeSpectrum R) : (N a).IsQuasicoherent := structureUnit_quasicoherent _
  let e (a : PrimeSpectrum R) := WP.Geometry.ModuleHomSheaf.UnitPullback.unitPullbackIso
    (pullback.fst (q f) (residueBase a))
  let U (_ : PUnit) : X.Opens := ⊤
  have hU : iSup U = ⊤ := by simp [U]
  let F (i : PUnit) : O.over (U i) ≅ SheafOfModules.unit (X.ringCatSheaf.over (U i)) :=
    Iso.refl _
  exact isConstructible_actualFiniteRelativeLineResidueNativeH1_finrank f O U F hU N e n

end WP.AlgebraicGeometry.MarkedCurves
