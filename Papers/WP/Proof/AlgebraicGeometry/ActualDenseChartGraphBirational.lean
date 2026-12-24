import Papers.WP.Proof.AlgebraicGeometry.ActualDenseChartGraphClosure
import Papers.WP.Proof.AlgebraicGeometry.ActualSchematicImageDominance
import Papers.WP.Proof.AlgebraicGeometry.ActualScalarGluedAtlas
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.Morphisms.Immersion

/-! The actual scheme-theoretic graph closure of an integral dense chart
is integral and has the same generic stalk as the original scheme. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves

variable {X P S : Scheme.{0}} (q : X ⟶ S) (p : P ⟶ S)
  (U : X.Opens) (a : U.toScheme ⟶ P) (ha : U.ι ≫ q = a ≫ p)
  [QuasiCompact (pullback.lift U.ι a ha)]

private abbrev j := pullback.lift U.ι a ha
private abbrev G := actualDenseChartGraphClosure q p U a ha
private abbrev b := actualDenseChartGraphClosure_chart q p U a ha
private abbrev e := actualDenseChartGraphClosure_projection q p U a ha

/-- The original open chart embeds openly in its actual graph closure. -/
theorem actualDenseChartGraphClosure_chart_isOpenImmersion : IsOpenImmersion (b q p U a ha) := by
  have : IsOpenImmersion (j q p U a ha ≫ pullback.fst q p) := by
    rw [pullback.lift_fst]
    infer_instance
  let : IsImmersion (j q p U a ha) := IsImmersion.of_comp _ (pullback.fst q p)
  exact inferInstanceAs (IsOpenImmersion (j q p U a ha).toImage)

/-- The closed graph of an actual nonempty affine chart of an integral
scheme is integral with the induced scheme structure. -/
theorem actualDenseChartGraphClosure_isIntegral [IsIntegral X] [Nonempty U] :
    IsIntegral (G q p U a ha) := by
  let : IsIntegral U.toScheme := isIntegral_of_isOpenImmersion U.ι
  let : QuasiCompact (b q p U a ha) := inferInstanceAs (QuasiCompact (j q p U a ha).toImage)
  let : IsDominant (b q p U a ha) := inferInstanceAs (IsDominant (j q p U a ha).toImage)
  let : IsSchemeTheoreticallyDominant (b q p U a ha) :=
    actualImage_toImage_schemeTheoreticallyDominant (j q p U a ha)
  let : IsReduced (G q p U a ha) := IsSchemeTheoreticallyDominant.isReduced (b q p U a ha)
  have h : DenseRange (b q p U a ha) := (b q p U a ha).denseRange
  have hIrr : IsIrreducible (Set.range (b q p U a ha)) := by
    rw [← Set.image_univ]
    exact (IrreducibleSpace.isIrreducible_univ ↥U.toScheme).image _
      (b q p U a ha).continuous.continuousOn
  let : IrreducibleSpace ↥(G q p U a ha) := by
    apply (irreducibleSpace_def _).mpr
    change IsIrreducible (Set.univ : Set (G q p U a ha))
    rw [← h.closure_eq]
    exact hIrr.closure
  exact isIntegral_of_irreducibleSpace_of_isReduced (G q p U a ha)

/-- The actual projection of the graph closure is an isomorphism on the
original generic stalk. -/
theorem actualDenseChartGraphClosure_projection_genericStalk_isIso
    [IsIntegral X] [Nonempty U] :
    let _ := actualDenseChartGraphClosure_isIntegral q p U a ha
    IsIso ((e q p U a ha).stalkMap (genericPoint ↥(G q p U a ha))) := by
  let : IsIntegral (G q p U a ha) := actualDenseChartGraphClosure_isIntegral q p U a ha
  let : IsOpenImmersion (b q p U a ha) :=
    actualDenseChartGraphClosure_chart_isOpenImmersion q p U a ha
  change IsIso ((e q p U a ha).stalkMap (genericPoint ↥(G q p U a ha)))
  let : IsIntegral U.toScheme := isIntegral_of_isOpenImmersion U.ι
  let u := genericPoint ↥U.toScheme
  have h : b q p U a ha u = genericPoint ↥(G q p U a ha) :=
    genericPoint_eq_of_isOpenImmersion (b q p U a ha)
  have : IsIso (((b q p U a ha) ≫ (e q p U a ha)).stalkMap u) := by
    rw [actualDenseChartGraphClosure_chart_projection]
    infer_instance
  rw [Scheme.Hom.stalkMap_comp] at this
  rw [← h]
  exact IsIso.of_isIso_comp_right _ ((b q p U a ha).stalkMap u)

set_option maxHeartbeats 900000 in
-- On the original open chart the graph is a closed section of the projection.
/-- A point of the original closed graph above its original domain lies
on the actual graph of the original morphism. -/
theorem actualDenseChartGraphClosure_overChart_mem_originalGraph [IsSeparated p]
    {z : ↥(pullback q p)} (hz : z ∈ Set.range (j q p U a ha).imageι)
    (hU : pullback.fst q p z ∈ U) : z ∈ Set.range (j q p U a ha) := by
  let k : pullback p (U.ι ≫ q) ⟶ pullback q p :=
    actualScalarChartMap p q (U.ι ≫ q) U.ι rfl ≫ (pullbackSymmetry p q).hom
  have H : IsPullback k (pullback.snd p (U.ι ≫ q)) (pullback.fst q p) U.ι := by
    let w := actualScalarChartMap_isPullback p q (U.ι ≫ q) U.ι rfl
    exact w.of_iso (Iso.refl _) (pullbackSymmetry p q) (Iso.refl _) (Iso.refl _)
      (by simp [k]) (by simp) (by simp) (by simp)
  let : IsOpenImmersion k := MorphismProperty.of_isPullback H.flip inferInstance
  let l : U.toScheme ⟶ pullback p (U.ι ≫ q) := pullback.lift a (𝟙 _) (by simpa using ha.symm)
  have : IsClosedImmersion (l ≫ pullback.snd p (U.ι ≫ q)) := by
    rw [pullback.lift_snd]
    infer_instance
  let : IsClosedImmersion l := IsClosedImmersion.of_comp l (pullback.snd p (U.ι ≫ q))
  have hl : l ≫ k = j q p U a ha := by
    apply pullback.hom_ext
    · simp only [k, j, Category.assoc, pullbackSymmetry_hom_comp_fst, actualScalarChartMap_snd,
        l, pullback.lift_snd_assoc, pullback.lift_fst]
      exact Category.id_comp _
    · simp [l, k, j]
  have hImage : Set.range (j q p U a ha).imageι = closure (k '' Set.range l) := by
    rw [Scheme.Hom.imageι, Scheme.IdealSheafData.range_subschemeι, Scheme.Hom.support_ker]
    congr 1
    rw [← hl]
    ext x
    simp only [Set.mem_range, Set.mem_image, Scheme.Hom.comp_apply]
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨l y, ⟨y, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
      exact ⟨y, rfl⟩
  obtain ⟨y, hy, _⟩ := Scheme.exists_preimage_of_isPullback H z ⟨_, hU⟩ rfl
  change k y = z at hy
  have hpre : k ⁻¹' Set.range (j q p U a ha).imageι = Set.range l := by
    rw [hImage]
    exact k.isOpenEmbedding.isOpenMap.preimage_closure_image
      k.isOpenEmbedding.injective k.continuous _ l.isClosedEmbedding.isClosed_range
  obtain ⟨w, hw⟩ : y ∈ Set.range l := hpre ▸ (show y ∈ k ⁻¹' Set.range (j q p U a ha).imageι by
    change k y ∈ Set.range (j q p U a ha).imageι
    rwa [hy])
  exact ⟨w, by rw [← hl, Scheme.Hom.comp_apply, hw, hy]⟩

end WP.AlgebraicGeometry.MarkedCurves
