import Papers.WP.Proof.AlgebraicGeometry.ActualStableGeometricPositiveCoverFromZeroSections
import Papers.WP.Proof.AlgebraicGeometry.ActualNormalizedPositiveGenusLogarithmicZero

/-! The actual comparison of normalized logarithmic lines transports
the original stable all-genus sections into the geometric positive cover. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.Prestable WP.Geometry.SectionConormal WP.Geometry.ModuleHomSheaf
open WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K] {g m : ℕ}
  (F : StableMarkedCurveFamily (Spec (CommRingCat.of K)) g m)

private abbrev X := F.prestable.curve
private abbrev q := F.prestable.projection
private abbrev s := F.prestable.marks
private abbrev Q := pullback.snd (q F) (𝟙 (Spec (CommRingCat.of K)))
private abbrev p := pullback.fst (q F) (𝟙 (Spec (CommRingCat.of K)))
private abbrev fibres := F.prestable.geometricFibres K (𝟙 (Spec (CommRingCat.of K)))

private instance geometricCoverComparisonProperProjection : IsProper (q F) := F.prestable.proper

omit [IsAlgClosed K] [CharZero K] in
private theorem totalNoetherian : IsNoetherian (X F) := by
  let _ := LocallyOfFiniteType.isLocallyNoetherian (q F)
  let _ := QuasiCompact.compactSpace_of_compactSpace (q F)
  exact ⟨⟩

omit [IsAlgClosed K] [CharZero K] in
private theorem totalReduced : IsReduced (X F) := by
  let _ : Flat (q F) := F.prestable.flat
  let _ : GeometricallyReduced (q F) := F.prestable.reduced
  exact GeometricallyReduced.isReduced_of_flat_of_isLocallyNoetherian (q F)

omit [IsAlgClosed K] [CharZero K] in
private theorem identityFibre_over : p F ≫ q F = Q F := by
  rw [pullback.condition, Category.comp_id]

omit [IsAlgClosed K] [CharZero K] in
private theorem totalPreconnected : PreconnectedSpace (X F) := by
  let _ : GeometricallyConnected (q F) := F.prestable.connected
  let _ : ConnectedSpace ↥(pullback (q F) (𝟙 (Spec (CommRingCat.of K)))) :=
    GeometricallyConnected.geometrically_connectedSpace _ _ _
      (IsPullback.of_hasPullback (q F) (𝟙 _))
  apply preconnectedSpace_iff_univ.mpr
  rw [← (p F).homeomorph.surjective.range_eq, ← Set.image_univ]
  exact isPreconnected_univ.image _ (p F).continuous.continuousOn

omit [IsAlgClosed K] [CharZero K] in
private theorem totalGenus : Module.finrank K (nativeStructureCohomology (q F) 1) = g := by
  have hG : Module.finrank K (nativeStructureCohomology (Q F) 1) = g := (fibres F).genus
  have h := (nativeStructureCohomologyIso (Q F) (q F) (asIso (p F))
    (identityFibre_over F) 1).finrank_eq
  exact h.trans hG

omit [IsAlgClosed K] [CharZero K] in
private def identityFibreIso :
    MarkedFamilyIso (q F) (Q F) (s F) (fibreMarks F.prestable (𝟙 _)) where
  iso := (asIso (p F)).symm
  hom_over := by
    change inv (p F) ≫ Q F = q F
    rw [← identityFibre_over F, IsIso.inv_hom_id_assoc]
  marks i := by
    apply (cancel_mono (p F)).mp
    change ((s F i) ≫ inv (p F)) ≫ p F = fibreMarks F.prestable (𝟙 _) i ≫ p F
    simp [fibreMarks, p]

omit [CharZero K] in
private theorem totalMarkedAutos_finite : Finite (MarkedFamilyIso (q F) (q F) (s F) (s F)) := by
  let _ := F.stable K (𝟙 (Spec (CommRingCat.of K)))
  let a := identityFibreIso F
  refine Finite.of_injective (fun b => a.symm.trans (b.trans a)) ?_
  intro b c h
  apply MarkedFamilyIso.ext_iso
  apply Iso.ext
  have hh := congrArg (fun x : MarkedFamilyIso (Q F) (Q F)
    (fibreMarks F.prestable (𝟙 _)) (fibreMarks F.prestable (𝟙 _)) => x.iso.hom) h
  change a.iso.inv ≫ (b.iso.hom ≫ a.iso.hom) = a.iso.inv ≫ (c.iso.hom ≫ a.iso.hom) at hh
  exact (cancel_mono a.iso.hom).mp ((cancel_epi a.iso.inv).mp hh)

variable {n : ℕ} (e : Fin (n + 1) ≃ IrreducibleComponent (X F))
private abbrev N (j : Fin (n + 1)) :=
  actualIntegralSchemeNormalization (actualReducedCurveComponent (e j))
private abbrev r (j : Fin (n + 1)) :=
  actualIntegralSchemeNormalizationMap (actualReducedCurveComponent (e j)) ≫
    actualReducedCurveComponentι (e j) ≫ q F
private abbrev δ (j : Fin (n + 1)) [IsReduced (X F)] [IsNoetherian (X F)] :=
  actualNormalizedComponentSpecialDivisorι (q F) e (s F) j F.prestable.section_eq
private abbrev hN := actualStableGeometricFamily_atWorstNodal F

set_option maxRecDepth 2500 in
set_option maxHeartbeats 2000000 in
-- Preserve both the literal nonzero section and its actual zero after the supplied module isomorphism.
/-- Genuine normalized logarithmic isomorphisms give one section with
an actual zero on every original normalized component. -/
theorem actualStableGeometricLogarithmic_hasNormalizedZeroSections_of_comparisons
    (hRange : 2 < 2 * g + m)
    (hCompare : let _ := totalReduced F
                let _ := totalNoetherian F
                ∀ j : Fin (n + 1),
                  let _ := actualNormalizedComponent_isSeparated (q F) e j (hN F)
                  let B := actualNormalizedComponentCanonicalModuleFrame (q F) e j (hN F)
                  let f := actualNormalizationComponentι (q F) e j ≫
                    (actualGenericStalkCoproductMap (X F)).fromNormalization
                  (Scheme.Modules.pullback f).obj
                    (actualStableCanonicalLogarithmicLine_arbitraryBase F) ≅
                    homSheaf (N F e j) (ideal (δ F e j)) (actualCanonicalModuleAtlasLine B)) :
    let _ := totalReduced F
    let _ := totalNoetherian F
    ActualNormalizedFramedModuleHasZeroSections (q F) e
      (actualStableCanonicalLogarithmicLine_arbitraryBase F) := by
  let _ := totalReduced F
  let _ := totalNoetherian F
  let _ := totalPreconnected F
  let _ := totalMarkedAutos_finite F
  change ActualNormalizedFramedModuleHasZeroSections (q F) e
    (actualStableCanonicalLogarithmicLine_arbitraryBase F)
  intro j
  let _ := actualNormalizedComponent_isSeparated (q F) e j (hN F)
  let B := actualNormalizedComponentCanonicalModuleFrame (q F) e j (hN F)
  let L := homSheaf (N F e j) (ideal (δ F e j)) (actualCanonicalModuleAtlasLine B)
  have hD : topologicalKrullDim (X F) ≤ 1 := (actualStableGeometricFamily_dimension F).le
  have h : Nonempty (ActualLineRationalZero (r F e j) L) :=
    exists_actualStableNormalizedLogarithmicSection_withRationalZero (q F) e (s F) j
      F.prestable.section_eq (hN F) hD hRange (totalGenus F)
  obtain ⟨w⟩ := h
  let E := hCompare j
  let t := w.value ≫ E.inv
  have ht : t ≠ 0 := by
    intro h
    apply w.value_ne_zero
    apply (cancel_mono E.inv).mp
    exact h.trans zero_comp.symm
  have hz : (Scheme.Modules.pullback w.point).map t = 0 := by
    change (Scheme.Modules.pullback w.point).map (w.value ≫ E.inv) = 0
    rw [Functor.map_comp, w.value_pullback_zero, zero_comp]
  exact ⟨w.point, t, ht, hz⟩

set_option maxRecDepth 2500 in
set_option maxHeartbeats 2000000 in
-- Preserve both the literal nonzero section and its actual zero after the supplied module isomorphism.
/-- Genuine isomorphisms with the actual branch-and-mark logarithmic
twists give the actual geometric logarithmic positive cover. -/
theorem actualStableGeometricLogarithmicProj_affinePositiveCover_of_normalizedComparisons
    (A : ActualStableLogarithmicFiniteFramesArbitraryBase F) (hRange : 2 < 2 * g + m)
    (hCompare : let _ := totalReduced F
                let _ := totalNoetherian F
                ∀ j : Fin (n + 1),
                  let _ := actualNormalizedComponent_isSeparated (q F) e j (hN F)
                  let B := actualNormalizedComponentCanonicalModuleFrame (q F) e j (hN F)
                  let f := actualNormalizationComponentι (q F) e j ≫
                    (actualGenericStalkCoproductMap (X F)).fromNormalization
                  (Scheme.Modules.pullback f).obj
                    (actualStableCanonicalLogarithmicLine_arbitraryBase F) ≅
                    homSheaf (N F e j) (ideal (δ F e j)) (actualCanonicalModuleAtlasLine B)) :
    actualStableLogarithmicProj_hasAffinePositiveCover_arbitraryBase F A := by
  apply actualStableGeometricLogarithmicProj_affinePositiveCover_of_normalizedZeroSections F A e
  exact actualStableGeometricLogarithmic_hasNormalizedZeroSections_of_comparisons
    F e hRange hCompare

end WP.AlgebraicGeometry.MarkedCurves
