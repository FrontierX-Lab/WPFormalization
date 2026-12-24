import Papers.WP.Proof.AlgebraicGeometry.ActualStableGeometricNormalizedConductorComparison

/-! The unmarked canonical line of the original family on each normalized fibre component. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R K : Type} [CommRing R] [Field K] [IsAlgClosed K] [CharZero K] {g : ℕ}
  (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g 1)
  (y : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of R))

private abbrev G := cartesianStableFamily F y
private abbrev C := (G F y).prestable.curve
private abbrev q := (G F y).prestable.projection
private abbrev π := pullback.fst F.prestable.projection y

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

private abbrev normalizationLine [IsReduced (C F y)] [IsNoetherian (C F y)] :=
  let hN := actualStableGeometricFamily_atWorstNodal (G F y)
  let _ := actualNormalizedComponent_isSeparated (q F y) e j hN
  let A := actualNormalizedComponentCanonicalModuleFrame (q F y) e j hN
  actualNormalizedComponentConductorTwist (q F y) e j (actualCanonicalModuleAtlasLine A)

set_option maxRecDepth 3300 in
set_option maxHeartbeats 3800000 in
-- Identify the composed inverse image with the two original pullbacks
-- before applying the conductor.
/-- The unmarked relative canonical line pulls back to the original canonical
line twisted by the conductor of the actual normalized geometric fibre component. -/
def actualForgetOnlyMarkCanonicalFibre_normalizedIso :
    let _ := fibreReduced F y
    let _ := fibreNoetherian F y
    (Scheme.Modules.pullback (ν F y e j ≫ π F y)).obj
      (actualStableCanonicalModuleLine_arbitraryBase F) ≅ normalizationLine F y e j := by
  let _ := fibreReduced F y
  let _ := fibreNoetherian F y
  let M := actualStableCanonicalModuleLine_arbitraryBase F
  let L := actualStableCanonicalModuleLine_arbitraryBase (G F y)
  let a := actualStableCanonicalModuleLine_baseChangeIso_arbitraryBase F y
  have hc := actualStableNormalizedCanonicalConductorComparison (G F y) e
  change ∀ i, Nonempty ((Scheme.Modules.pullback (ν F y e i)).obj L ≅
    normalizationLine F y e i) at hc
  let b := (hc j).some
  exact ((Scheme.Modules.pullbackComp (ν F y e j) (π F y)).app M).symm ≪≫
    (Scheme.Modules.pullback (ν F y e j)).mapIso a ≪≫ b

end WP.AlgebraicGeometry.MarkedCurves
