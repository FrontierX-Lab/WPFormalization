import Papers.WP.Proof.AlgebraicGeometry.ActualProperReducedCurveNativeH1
import Papers.WP.Proof.AlgebraicGeometry.ActualStableScalarGenericGenus

/-! The original geometric generic fibre of the finite stable coefficient
model is prestable of the original genus with no cohomology premise. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves

/-- Every original proper nodal field curve has finite native first
structure cohomology over its actual field, even without a genus choice. -/
theorem actualProperNodalCurve_nativeH1_finite {K : Type} [Field K] {X : Scheme.{0}}
    (q : X ⟶ Spec (CommRingCat.of K)) [IsProper q] (h : AtWorstNodal q) :
    Module.Finite K (nativeStructureCohomology q 1) := by
  let : IsReduced X := atWorstNodal_isReduced q h
  exact actualProperReducedCurve_nativeH1_finite q
    (WP.AlgebraicGeometry.actualNodalCurve_dimensionLeOne q h)

variable (A K L : Type) [CommRing A] [IsDomain A] [IsNoetherianRing A] [Field K] [Field L]
  [Algebra A K] [IsFractionRing A K] [Algebra K L] [Algebra A L] [IsScalarTower A K L]
  [IsAlgClosed L] [Algebra.IsAlgebraic K L]

private abbrev scalar (A B : Type) [CommRing A] [CommRing B] [Algebra A B] :=
  Spec.map (CommRingCat.ofHom (algebraMap A B))

include K in
/-- The actual injective finite stable coefficient model has a genuine
geometric generic prestable fibre with the original native genus. -/
theorem actualStableScalarModel_genericPrestable
    {R : Type} [CommRing R] [Algebra A R] {X : Scheme.{0}} {g n : ℕ}
    (b : Spec (CommRingCat.of A) ⟶ Spec (CommRingCat.of ℂ))
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n)
    (hAR : Function.Injective (algebraMap A R)) (p : X ⟶ Spec (CommRingCat.of A))
    [IsProper p] [Flat p] [LocallyOfFinitePresentation p] (hp : HasActualNodalFieldFibres p)
    (E : F.prestable.curve ≅ pullback (scalar A R) p)
    (hE : E.hom ≫ pullback.fst _ _ = F.prestable.projection) :
    Nonempty (PrestableFieldFibre (pullback.fst (scalar A L) p) g) := by
  let a := scalar A L
  have hN : AtWorstNodal (pullback.fst a p) :=
    atWorstNodal_transport (pullbackSymmetry a p).symm _
      (pullbackSymmetry_inv_comp_fst a p) (hp L a)
  exact actualStableScalarModel_genericPrestable_of_finiteH1 A K L b F hAR p hp E hE
    (actualProperNodalCurve_nativeH1_finite (pullback.fst a p) hN)

end WP.AlgebraicGeometry.MarkedCurves
