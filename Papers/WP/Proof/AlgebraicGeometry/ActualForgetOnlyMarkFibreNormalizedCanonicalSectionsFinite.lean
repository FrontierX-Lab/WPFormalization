import Papers.WP.Proof.AlgebraicGeometry.ActualPointedPrestableGeometricFibreStructure
import Papers.WP.Proof.AlgebraicGeometry.ActualNormalizedConductorTwistSectionsFinite
import Papers.WP.Proof.AlgebraicGeometry.ActualNormalizedLineSectionIsoTransport
import Papers.WP.Proof.AlgebraicGeometry.ActualStableGeometricNormalizedConductorComparison

/-! The normalized original canonical line has finite global sections
with its original affine ground action. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.AlgebraicGeometry WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.CurveGenus
open WP.Geometry.Prestable WP.Geometry.GroundSections WP.Geometry.SectionConormal

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R K : Type} [CommRing R] [Field K] [IsAlgClosed K] [CharZero K] {g : ℕ}
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g 1)
    (y : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of R))

private abbrev G := cartesianStableFamily F y
private abbrev C := (G F y).prestable.curve
private abbrev q := (G F y).prestable.projection
private abbrev T := F.prestable.geometricFibres K y

variable {n : ℕ} (e : Fin (n + 1) ≃ IrreducibleComponent (C F y))

private abbrev ν (i : Fin (n + 1)) :=
  actualIntegralSchemeNormalizationMap (actualReducedCurveComponent (e i)) ≫
    actualReducedCurveComponentι (e i)

set_option maxRecDepth 4200 in
set_option maxHeartbeats 5800000 in
-- Compare the actual normalized conductor twist to the canonical line in the original frames.
/-- On each original normalized fibre component, the unmarked relative
canonical module has finite-dimensional original ground sections. -/
theorem actualForgetOnlyMarkFibre_normalizedCanonical_globalSections_finite (k : Fin (n + 1)) :
    Module.Finite K (((affineGroundModuleSheafFunctor (ν F y e k ≫ q F y)).obj
      ((Scheme.Modules.pullback (ν F y e k)).obj
        (actualStableCanonicalModuleLine_arbitraryBase (G F y)))).obj.obj (op ⊤)) := by
  let _ : IsReduced (C F y) := actualPointedPrestableGeometricFibre_isReduced F.prestable y
  let _ : IsNoetherian (C F y) := actualPointedPrestableGeometricFibre_isNoetherian F.prestable y
  let _ : IsProper (q F y) := (T F y).proper
  let M := actualStableCanonicalModuleLine_arbitraryBase (G F y)
  let b (k : Fin (n + 1)) := actualNormalizationComponentι (q F y) e k ≫
    (actualGenericStalkCoproductMap (C F y)).fromNormalization
  have hν (k : Fin (n + 1)) : b k = ν F y e k :=
    actualNormalizationComponentι_comp_normalization (q F y) e k
  let _ := actualNormalizedComponent_isSeparated (q F y) e k (T F y).nodal
  let r := ν F y e k ≫ q F y
  let Q := actualNormalizedComponentCanonicalModuleFrame (q F y) e k (T F y).nodal
  let H := actualNormalizedComponentConductorTwist (q F y) e k (actualCanonicalModuleAtlasLine Q)
  let _ : Module.Finite K (((affineGroundModuleSheafFunctor r).obj H).obj.obj (op ⊤)) := by
    change Module.Finite K (((affineGroundModuleSheafFunctor
      (ν F y e k ≫ q F y)).obj H).obj.obj (op ⊤))
    unfold ν
    rw [Category.assoc]
    exact actualNormalizedConductorTwist_globalSections_finite (q F y) e k
      (T F y).nodal (T F y).dimension.le
  obtain ⟨D⟩ := actualStableNormalizedCanonicalConductorComparison (G F y) e k
  have D₀ : (Scheme.Modules.pullback (b k)).obj M ≅ H := D
  let D₁ := ((Scheme.Modules.pullbackCongr (hν k)).app M).symm ≪≫ D₀
  exact actualGroundGlobalSections_finite_of_moduleIso r D₁

end WP.AlgebraicGeometry.MarkedCurves
