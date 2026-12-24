import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteRelativeProjectiveLineLaurentDifference
import Papers.WP.Proof.AlgebraicGeometry.ActualAffineFramedModuleFlat
import Papers.WP.Proof.AlgebraicGeometry.ActualGroundModuleTwoOpenLift
import Papers.WP.Proof.AlgebraicGeometry.ActualGroundModuleAffineBaseChange

/-! Lifting original residue sections along a finite relative projective-line
map over a local ground, using its literal two affine charts. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace Polynomial
open WP.Geometry.RelativeP1 WP.AlgebraicGeometry WP.AlgebraicGeometry.AffineH1
open WP.AlgebraicGeometry.CurveGenus WP.AlgebraicGeometry.ProjectiveH1
open scoped WP.Geometry.RelativeP1

namespace WP.AlgebraicGeometry.MarkedCurves

/-- A line with actual Zariski frames over a flat scheme has ground-flat
sections on every genuine affine open. -/
theorem actualGroundAffineFramedModule_flat
    {R : Type} [CommRing R] {X : Scheme.{0}}
    (q : X ⟶ Spec (CommRingCat.of R)) [Flat q] (M : X.Modules) [M.IsQuasicoherent]
    {ι : Type} (O : ι → X.Opens)
    (F : ∀ i, M.over (O i) ≅ SheafOfModules.unit (X.ringCatSheaf.over (O i)))
    (hO : iSup O = ⊤) (U : X.Opens) (hU : IsAffineOpen U) :
    Module.Flat R (((affineGroundModuleSheafFunctor q).obj M).obj.obj (op U)) := by
  let A := Γ(X, U)
  let c := affineGroundConstants q U
  let : Algebra R A := c.hom.toAlgebra
  let : Module R Γ(M, U) := Module.compHom _ c.hom
  let : IsScalarTower R A Γ(M, U) := IsScalarTower.of_compHom R A Γ(M, U)
  have h₀ : (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom.Flat :=
    RingHom.Flat.of_bijective (ConcreteCategory.bijective_of_isIso _)
  have h₁ : (q.appLE ⊤ U (by simp)).hom.Flat := q.flat_appLE (isAffineOpen_top _) hU (by simp)
  let : Module.Flat R A := h₀.comp h₁
  let : Module.Flat A Γ(M, U) := actualAffineOpenFramedModule_flat M O F hO U hU
  let : Module.Flat R Γ(M, U) := Module.Flat.trans R A Γ(M, U)
  let e : (((affineGroundModuleSheafFunctor q).obj M).obj.obj (op U)) ≃ₗ[R] Γ(M, U) :=
    { AddEquiv.refl _ with map_smul' := fun a x => affineGroundModuleSheafFunctor_smul q M U a x }
  exact Module.Flat.of_linearEquiv e

variable {K R : Type} [Field K] [CommRing R] [IsLocalRing R]
    {ρ : Polynomial K →+* R} {X : Scheme.{0}} (f : X ⟶ Line K R ρ)

private abbrev q := f ≫ toBase K R ρ
private abbrev k := IsLocalRing.ResidueField R
private abbrev r := Spec.map (CommRingCat.ofHom (algebraMap R (k (R := R))))
private abbrev U (i : Bool) := f ⁻¹ᵁ (polynomialChart K R ρ i).opensRange

set_option maxHeartbeats 1300000 in
-- The affine comparisons are those of the actual residue pullback square.
/-- When the residue line has vanishing native H¹, every actual residue
section of a rank-one line on a finite relative source lifts. -/
theorem actualFiniteRelativeProjectiveLine_framedModule_liftResidueSections
    [IsFinite f] [Flat (q f)] (M : X.Modules) [M.IsQuasicoherent]
    {ι : Type} (O : ι → X.Opens)
    (F : ∀ i, M.over (O i) ≅ SheafOfModules.unit (X.ringCatSheaf.over (O i)))
    (hO : iSup O = ⊤) {Y : Scheme.{0}} {g : Y ⟶ X}
    {p : Y ⟶ Spec (CommRingCat.of (k (R := R)))}
    (h : IsPullback g p (q f) (r (R := R)))
    (N : Y.Modules) (e : (Scheme.Modules.pullback g).obj M ⟶ N) [IsIso e]
    [HasExt.{0} (AdditiveSheaves Y)]
    (hH1 : Subsingleton (((SheafOfModules.toSheaf Y.ringCatSheaf).obj N).H 1)) :
    Function.Surjective (actualGroundPullbackSection (q f) p g h.w M N e ⊤) := by
  have hCover : iSup (U f) = ⊤ := f.iSup_preimage_eq_top (twoChartCover K R ρ).iSup_opensRange
  have hAff (i : Bool) : IsAffineOpen (U f i) :=
    (isAffineOpen_opensRange (polynomialChart K R ρ i)).preimage f
  have hOverlap : IsAffineOpen (U f false ⊓ U f true) := by
    rw [← f.preimage_inf, ← laurentOverlap_range]
    exact (isAffineOpen_opensRange (laurentOverlap ρ)).preimage f
  let : Module.Flat R (((affineGroundModuleSheafFunctor (q f)).obj M).obj.obj
      (op (U f false ⊓ U f true))) :=
    actualGroundAffineFramedModule_flat (q f) M O F hO _ hOverlap
  let : Module.Finite R ((((affineGroundModuleSheafFunctor (q f)).obj M).obj.obj
      (op (U f false ⊓ U f true))) ⧸
      LinearMap.range (actualTwoOpenDifference ((affineGroundModuleSheafFunctor (q f)).obj M)
        (U f))) := actualFiniteRelativeProjectiveLine_framedModule_twoOpenDifference_finiteQuotient
          f M O F hO
  exact actualGroundPullbackTopSections_surjective_of_twoOpenResidueH1_zero
    (q f) p g h.w M N e (U f) hCover hH1
    (fun i => actualGroundPullbackSectionTensor_bijective_of_affine h M N e _ (hAff i))
    (actualGroundPullbackSectionTensor_bijective_of_affine h M N e _ hOverlap)

end WP.AlgebraicGeometry.MarkedCurves
