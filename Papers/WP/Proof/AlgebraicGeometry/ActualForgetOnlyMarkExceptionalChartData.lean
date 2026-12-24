import Papers.WP.Proof.AlgebraicGeometry.ActualNodalLinePowerExceptionalChart
import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkBadFibreNormalizedFullSection

/-! The original positive canonical chart around the exceptional component records
its two original attachment nodes and the four corresponding conductor points. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.AlgebraicGeometry WP.AlgebraicGeometry.CurveGenus WP.Geometry.Prestable
open WP.Geometry.SectionConormal

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R K : Type} [CommRing R] [Field K] [IsAlgClosed K] [CharZero K] {g : ℕ}
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g 1)
    (y : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of R))

private abbrev X := F.prestable.curve
private abbrev C := (cartesianStableFamily F y).prestable.curve
private abbrev q := (cartesianStableFamily F y).prestable.projection
private abbrev L := actualStableCanonicalModuleLine_arbitraryBase F
private abbrev f := pullback.fst F.prestable.projection y

variable {m : ℕ} (O : Fin m → (X F).Opens)
    (A : ∀ i, (L F).over (O i) ≅ SheafOfModules.unit ((X F).ringCatSheaf.over (O i)))

private abbrev u (i j : Fin m) : Γ(X F, O i ⊓ O j) := actualOpenFrameTransition O A i j
private abbrev V (i : Fin m) := f F y ⁻¹ᵁ O i
private abbrev v := actualZariskiGluedLine_restrictTransition O (u F O A) (f F y)

variable {n : ℕ} (e : Fin (n + 1) ≃ IrreducibleComponent (C F y)) (j : Fin (n + 1))

section Geometric

variable [IsReduced (C F y)] [IsNoetherian (C F y)] [IsProper (q F y)]

private abbrev fN := (actualGenericStalkCoproductMap (C F y)).fromNormalization
private abbrev sN := actualNodalSingularι (q F y)
private abbrev a := pullback.fst (fN F y) (sN F y)
private abbrev b := pullback.snd (fN F y) (sN F y)
private abbrev π := actualNormalizationComponentι (q F y) e
private abbrev badBranches := (a F y) ⁻¹' Set.range (π F y e j)

set_option maxHeartbeats 6500000 in
-- The original structure uses the nonlinear section degree and genuine conductor points.
/-- The genuine canonical chart and point identifications for the exceptional component. -/
structure ActualForgetOnlyMarkExceptionalChartData where
  degree : ℕ
  positive : 0 < degree
  sectionPower : actualZariskiLinePowerSections (V F y O) (v F y O A) degree
  exceptional_full : (π F y e j ≫ fN F y) ⁻¹ᵁ
    actualZariskiLinePowerSections_nonvanishing (V F y O) (v F y O A) sectionPower = ⊤
  retained_affine : ∀ k, k ≠ j → IsAffineOpen ((π F y e k ≫ fN F y) ⁻¹ᵁ
    actualZariskiLinePowerSections_nonvanishing (V F y O) (v F y O A) sectionPower)
  exceptional₀ : actualNodalNormalizedConductor (q F y)
  exceptional₁ : actualNodalNormalizedConductor (q F y)
  retained₀ : actualNodalNormalizedConductor (q F y)
  retained₁ : actualNodalNormalizedConductor (q F y)
  distinct : b F y exceptional₀ ≠ b F y exceptional₁
  singular : let U : (C F y).Opens :=
      actualZariskiLinePowerSections_nonvanishing (V F y O) (v F y O A) sectionPower
    (sN F y ⁻¹' (U : Set (C F y))) = {b F y exceptional₀, b F y exceptional₁}
  exceptionalBranches : badBranches F y e j = {exceptional₀, exceptional₁}
  retained₀_not_exceptional : retained₀ ∉ badBranches F y e j
  retained₁_not_exceptional : retained₁ ∉ badBranches F y e j
  fibre₀ : ((b F y) ⁻¹' {b F y exceptional₀}) = {exceptional₀, retained₀}
  fibre₁ : ((b F y) ⁻¹' {b F y exceptional₁}) = {exceptional₁, retained₁}

end Geometric

end WP.AlgebraicGeometry.MarkedCurves
