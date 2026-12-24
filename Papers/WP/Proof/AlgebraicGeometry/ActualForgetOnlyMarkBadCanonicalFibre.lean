import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkCanonicalFibre
import Papers.WP.Proof.AlgebraicGeometry.ActualNormalizedTwoBranchConductorTwistUnit

/-! The original unmarked canonical line is trivial on the normalized destabilizing component. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus WP.Geometry.SectionConormal

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R K : Type} [CommRing R] [Field K] [IsAlgClosed K] [CharZero K] {g : ℕ}
  (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g 1)
  (y : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of R))

private abbrev G := cartesianStableFamily F y
private abbrev C := (G F y).prestable.curve
private abbrev q := (G F y).prestable.projection

private instance : IsProper (q F y) := (G F y).prestable.proper

omit [IsAlgClosed K] [CharZero K] in
private theorem fibreNoetherian : IsNoetherian (C F y) := by
  let _ := LocallyOfFiniteType.isLocallyNoetherian (q F y)
  let _ := QuasiCompact.compactSpace_of_compactSpace (q F y)
  exact ⟨⟩

omit [IsAlgClosed K] [CharZero K] in
private theorem fibreReduced : IsReduced (C F y) := by
  let _ : Flat (q F y) := (G F y).prestable.flat
  let _ : GeometricallyReduced (q F y) := (G F y).prestable.reduced
  exact GeometricallyReduced.isReduced_of_flat_of_isLocallyNoetherian (q F y)

variable {n : ℕ} (e : Fin (n + 1) ≃ IrreducibleComponent (C F y)) (j : Fin (n + 1))

private abbrev ν [IsReduced (C F y)] [IsNoetherian (C F y)] :=
  actualNormalizationComponentι (q F y) e j ≫
    (actualGenericStalkCoproductMap (C F y)).fromNormalization

private abbrev r :=
  (actualIntegralSchemeNormalizationMap (actualReducedCurveComponent (e j)) ≫
    actualReducedCurveComponentι (e j)) ≫ q F y

set_option maxRecDepth 3300 in
set_option maxHeartbeats 2400000 in
-- Use the literal conductor comparison for the original family's unmarked line.
/-- On the actual rational normalized component with two original branches, the original
unmarked relative canonical line becomes the structure sheaf. -/
def actualForgetOnlyMarkBadCanonicalFibre_unitIso
    (hGenus : Module.finrank K (nativeStructureCohomology (r F y e j) 1) = 0)
    (hBranches :
      let _ := fibreReduced F y
      let _ := fibreNoetherian F y
      Nat.card (originalNormalizedSpecialPoints (q F y) e
        (Fin.elim0 : Fin 0 → (Spec (CommRingCat.of K) ⟶ C F y)) j) = 2) :
    let _ := fibreReduced F y
    let _ := fibreNoetherian F y
    (Scheme.Modules.pullback (ν F y e j ≫ pullback.fst F.prestable.projection y)).obj
      (actualStableCanonicalModuleLine_arbitraryBase F) ≅
        unit (actualIntegralSchemeNormalization (actualReducedCurveComponent (e j))) := by
  let _ := fibreReduced F y
  let _ := fibreNoetherian F y
  let hN := actualStableGeometricFamily_atWorstNodal (G F y)
  let A := actualNormalizedComponentCanonicalModuleFrame (q F y) e j hN
  have hDim : topologicalKrullDim (C F y) ≤ 1 := (actualStableGeometricFamily_dimension (G F y)).le
  let b := actualNormalizedTwoBranchConductorTwistUnitIso (q F y) e j hN hDim hGenus hBranches A
  exact actualForgetOnlyMarkCanonicalFibre_normalizedIso F y e j ≪≫ b

end WP.AlgebraicGeometry.MarkedCurves
