import Papers.WP.Proof.AlgebraicGeometry.ActualStableGeometricNormalizedConductorComparison
import Papers.WP.Proof.AlgebraicGeometry.ActualPrestableCanonicalLogarithmic

/-! The original normalized conductor comparison for an actual prestable
geometric family, with the true ordered marking twist kept in the pullback. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.Prestable WP.Geometry.ModuleHomSheaf WP.Geometry.ModuleHomSheaf.Pullback

namespace WP.AlgebraicGeometry.MarkedCurves.PrestableLog

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K] {g m : ℕ}
  (F : PointedPrestableFamily (Spec (CommRingCat.of K)) g m)

private abbrev X := F.curve
private abbrev q := F.projection

local instance stableGeometricConductorProperProjection : IsProper (q F) := F.proper

private abbrev G := F.geometricFibres K (𝟙 (Spec (CommRingCat.of K)))

omit [IsAlgClosed K] [CharZero K] in
/-- The geometric family over an algebraically closed field is
already genuinely nodal on its original total curve. -/
theorem geometricFamily_atWorstNodal : AtWorstNodal (q F) := by
  let p := pullback.fst (q F) (𝟙 (Spec (CommRingCat.of K)))
  let E := asIso p
  have h : E.hom ≫ q F = pullback.snd (q F) (𝟙 _) := by
    change p ≫ q F = _
    rw [pullback.condition, Category.comp_id]
  exact atWorstNodal_transport E _ h (G F).nodal

omit [IsAlgClosed K] [CharZero K] in
/-- The original total scheme over a geometric field has dimension one. -/
theorem geometricFamily_dimension : topologicalKrullDim (X F) = 1 := by
  let p := pullback.fst (q F) (𝟙 (Spec (CommRingCat.of K)))
  exact (IsHomeomorph.topologicalKrullDim_eq _ p.homeomorph.isHomeomorph).symm.trans
    (G F).dimension

omit [IsAlgClosed K] [CharZero K] in
private theorem totalSeparated : (X F).IsSeparated := by
  refine ⟨?_⟩
  rw [← terminal.comp_from (q F)]
  infer_instance

omit [IsAlgClosed K] [CharZero K] in
private theorem totalNoetherian : IsNoetherian (X F) := by
  let _ := LocallyOfFiniteType.isLocallyNoetherian (q F)
  let _ := QuasiCompact.compactSpace_of_compactSpace (q F)
  exact ⟨⟩

omit [IsAlgClosed K] [CharZero K] in
private theorem totalReduced : IsReduced (X F) := by
  let _ : Flat (q F) := F.flat
  let _ : GeometricallyReduced (q F) := F.reduced
  exact GeometricallyReduced.isReduced_of_flat_of_isLocallyNoetherian (q F)

private def canonicalFrames (x : X F) : ActualRelativeCanonicalModuleFrame (q F) x := by
  let _ : Flat (q F) := F.flat
  let _ : LocallyOfFinitePresentation (q F) := F.lfp
  exact actualRelativeCanonicalModuleFrameChoice_arbitraryBase (q F)
    (fun K _ f => (F.geometricFibres K f).nodal) x

variable {n : ℕ} (e : Fin (n + 1) ≃ IrreducibleComponent (X F))

private abbrev N (j : Fin (n + 1)) :=
  actualIntegralSchemeNormalization (actualReducedCurveComponent (e j))
private abbrev hN := geometricFamily_atWorstNodal F
private abbrev ν (j : Fin (n + 1)) [IsReduced (X F)] [IsNoetherian (X F)] :=
  actualNormalizationComponentι (q F) e j ≫ (actualGenericStalkCoproductMap (X F)).fromNormalization
private abbrev target (j : Fin (n + 1)) [IsReduced (X F)] [IsNoetherian (X F)] :=
  let _ := actualNormalizedComponent_isSeparated (q F) e j (hN F)
  let A := actualNormalizedComponentCanonicalModuleFrame (q F) e j (hN F)
  actualNormalizedComponentConductorTwist (q F) e j (actualCanonicalModuleAtlasLine A)

set_option maxRecDepth 3300 in
set_option maxHeartbeats 5200000 in
-- Apply the actual global normalization theorem to the original prestable geometric atlas.
/-- The normalized canonical conductor comparison is available for
any original prestable geometric family and its actual finite components. -/
theorem normalizedCanonicalConductorComparison :
    let _ := totalReduced F
    let _ := totalNoetherian F
    ∀ j, Nonempty ((Scheme.Modules.pullback (ν F e j)).obj
      (canonicalModuleLine F) ≅ target F e j) := by
  let _ := totalReduced F
  let _ := totalNoetherian F
  let _ := totalSeparated F
  change ∀ j, Nonempty ((Scheme.Modules.pullback (ν F e j)).obj
    (canonicalModuleLine F) ≅ target F e j)
  intro j
  let _ := actualNormalizedComponent_isSeparated (q F) e j (hN F)
  let A := canonicalFrames F
  let B := actualNormalizedComponentCanonicalModuleFrame (q F) e j (hN F)
  have hD : topologicalKrullDim (X F) ≤ 1 := (geometricFamily_dimension F).le
  obtain ⟨_, _, a, _, _⟩ := exists_actualNormalizedCanonicalConductorTwist_global
    (q F) e j A B (hN F) hD
  change Nonempty ((Scheme.Modules.pullback (ν F e j)).obj (actualCanonicalModuleAtlasLine A) ≅
    target F e j)
  let h := actualNormalizationComponentι_comp_normalization (q F) e j
  exact ⟨(Scheme.Modules.pullbackCongr h).app (actualCanonicalModuleAtlasLine A) ≪≫ a⟩

set_option maxRecDepth 2900 in
set_option maxHeartbeats 4200000 in
-- Move only the actual marked ideal through the literal pullback comparison.
/-- The normalized pullback of the original prestable logarithmic line
is the Hom against the true pulled marking ideal in its conductor twist. -/
def normalizedLogarithmic_markedConductorIso
    (j : Fin (n + 1)) :
    let _ := totalReduced F
    let _ := totalNoetherian F
    (Scheme.Modules.pullback (ν F e j)).obj (canonicalLogarithmicLine F) ≅
      homSheaf (N F e j) ((Scheme.Modules.pullback (ν F e j)).obj (markingIdealModule F))
        (target F e j) := by
  let _ := totalReduced F
  let _ := totalNoetherian F
  let I := markingIdealModule F
  let M := canonicalModuleLine F
  let u := ν F e j
  let c := comparison u I M
  let : IsIso c := markedLogarithmicTwist_homComparison_isIso F u M
  let e₀ := Classical.choice (normalizedCanonicalConductorComparison F e j)
  exact asIso c ≪≫ homIso (N F e j) (Iso.refl _) e₀

end WP.AlgebraicGeometry.MarkedCurves.PrestableLog
