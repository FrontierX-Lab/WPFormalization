import Papers.WP.Proof.AlgebraicGeometry.ActualGroundUniversalSections
import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteRelativeProjectiveLineQuotientLift
import Papers.WP.Proof.AlgebraicGeometry.ActualNormalizedPoleComplex
import Papers.WP.Proof.AlgebraicGeometry.ActualRelativeThreeTermCechLift

/-! First cohomology on the closed fibre of a genuine finite projection
controls the natural section map for arbitrary change of its local ground. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace Polynomial
open WP.Geometry.RelativeP1 WP.AlgebraicGeometry WP.AlgebraicGeometry.AffineH1
open WP.AlgebraicGeometry.CurveGenus WP.AlgebraicGeometry.ProjectiveH1
open scoped WP.Geometry.RelativeP1

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K R B : Type} [Field K] [CommRing R] [IsLocalRing R] [CommRing B] [Algebra R B]
  {ρ : Polynomial K →+* R} {X : Scheme.{0}} (f : X ⟶ Line K R ρ)

private abbrev q := f ≫ toBase K R ρ
private abbrev k := IsLocalRing.ResidueField R
private abbrev r := Spec.map (CommRingCat.ofHom (algebraMap R (k (R := R))))
private abbrev U (i : Bool) := f ⁻¹ᵁ (polynomialChart K R ρ i).opensRange

set_option maxHeartbeats 1400000 in
-- Use the actual residue and scalar squares on the same two Laurent charts.
/-- If the actual residue fibre has zero native H¹, the section module of the
original framed line is flat and commutes with every affine base change. -/
theorem actualFiniteRelativeProjectiveLine_framedModule_universalSections
    [IsFinite f] [Flat (q f)] (M : X.Modules) [M.IsQuasicoherent]
    {ι : Type} (O : ι → X.Opens)
    (F : ∀ i, M.over (O i) ≅ SheafOfModules.unit (X.ringCatSheaf.over (O i)))
    (hO : iSup O = ⊤)
    {Z : Scheme.{0}} {j : Z ⟶ X} {p₀ : Z ⟶ Spec (CommRingCat.of (k (R := R)))}
    (H₀ : IsPullback j p₀ (q f) (r (R := R)))
    (P : Z.Modules) (e₀ : (Scheme.Modules.pullback j).obj M ⟶ P) [IsIso e₀]
    [HasExt.{0} (AdditiveSheaves Z)]
    (hH1 : Subsingleton (((SheafOfModules.toSheaf Z.ringCatSheaf).obj P).H 1))
    {Y : Scheme.{0}} {g : Y ⟶ X} {p : Y ⟶ Spec (CommRingCat.of B)}
    (H : IsPullback g p (q f) (Spec.map (CommRingCat.ofHom (algebraMap R B))))
    (N : Y.Modules) (e : (Scheme.Modules.pullback g).obj M ⟶ N) [IsIso e] :
    Module.Flat R (((affineGroundModuleSheafFunctor (q f)).obj M).obj.obj (op ⊤)) ∧
      Function.Bijective (actualGroundPullbackSectionTensor (q f) p g H.w M N e ⊤) := by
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
      (actualTwoOpenDifference ((affineGroundModuleSheafFunctor (q f)).obj M) (U f)).range) :=
    actualFiniteRelativeProjectiveLine_framedModule_twoOpenDifference_finiteQuotient f M O F hO
  let F₀ := (affineGroundModuleSheafFunctor (q f)).obj M
  let d := actualTwoOpenDifference F₀ (U f)
  have hd : Function.Surjective d :=
    actualGroundTwoOpenDifference_surjective_of_residueH1_zero M P e₀
      (U f) H₀ hCover hAff hOverlap hH1
  let : Subsingleton (F₀.obj.obj (op (U f false ⊓ U f true)) ⧸ d.range) :=
    Submodule.Quotient.subsingleton_iff.mpr (LinearMap.range_eq_top.mpr hd)
  have hFlat (i : Bool) : Module.Flat R (F₀.obj.obj (op (U f i))) :=
    actualGroundAffineFramedModule_flat (q f) M O F hO _ (hAff i)
  let := hFlat false
  let := hFlat true
  let : Module.Flat R (F₀.obj.obj (op (U f false)) × F₀.obj.obj (op (U f true))) :=
    actualFlatCochainPair _ _
  let : Module.Flat R d.ker := actualLinearMap_ker_flat_of_surjective d hd
  refine ⟨Module.Flat.of_linearEquiv (actualTwoOpenTopSectionsEquivKernel F₀ (U f) hCover), ?_⟩
  exact actualGroundPullbackTopSectionsTensor_bijective_of_projectiveCokernel
    H M N e (U f) hCover hAff hOverlap

end WP.AlgebraicGeometry.MarkedCurves
