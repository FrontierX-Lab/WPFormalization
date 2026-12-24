import Papers.WP.Proof.RandomGeometry.V5BCNative.RootSourceAttachment.Attachment
import Papers.WP.Proof.RandomGeometry.V5BCNative.OrdinaryOffspring.BlackRootActualKestenLaw

/-! The actual infinite area-root law retains its complete decoration and
reads the native decorated black Kesten trajectory at its selected port. -/
noncomputable section
set_option autoImplicit false

namespace WP.V5.Brownian.BC.RootSourceAttachment

open MeasureTheory Common VertexRoot RootCone RootPrefixGeometry OrdinaryOffspring

/-- Read the area-root angles, triangle mark, marked port and every other
child, together with the actual infinite child's decorated Kesten spine. -/
def originalAreaRootKestenReadout (d : InfiniteStarSeed) :
    CompleteDecoration × (ℕ → OriginalBlackKestenDecoration) :=
  (⟨d.1, (d.2.1, ⟨d.2.2.1, d.2.2.2.1⟩)⟩,
    originalBlackKestenSpineReadout d.2.2.2.2.val)

theorem measurable_originalAreaRootKestenReadout : Measurable originalAreaRootKestenReadout := by
  apply WP.V5.BC.measurable_sigma_sections
  intro p
  apply PackedTrace.measurable_prod_sigma_sections
  intro I
  have hComplete : Measurable (fun q : (Coordinates p.shape × PatchRootMark p) ×
      (OtherChildren p I × Spine (Real.pi / 2)) =>
        (⟨p, (q.1, ⟨I, q.2.1⟩)⟩ : CompleteDecoration)) :=
    (WP.V5.BC.measurable_sigma_inclusion p).comp
      (measurable_fst.prodMk ((WP.V5.BC.measurable_sigma_inclusion I).comp measurable_snd.fst))
  exact hComplete.prodMk (measurable_originalBlackKestenSpineReadout.comp
    (measurable_subtype_coe.comp measurable_snd.snd))

/-- The original infinite area-root law gives the actual `K q / E_q K`
root, uniform marked port and ordinary finite other children, independently
of the full decorated black Kesten spine placed at that port. -/
theorem actual_infiniteStarLaw_complete_blackKesten (S : ClassicalSpineSource halfType) :
    (infiniteStarLaw S).map originalAreaRootKestenReadout =
      infiniteCompleteDecorationLaw.prod
        (Measure.infinitePi (fun _ : ℕ => originalBlackKestenRootAndSides)) := by
  let ν : Measure (Spine (Real.pi / 2)) := S.probability
  let sourceProbability : IsProbabilityMeasure ν := S.isProbability
  let spineReadout (w : Spine (Real.pi / 2)) := originalBlackKestenSpineReadout w.val
  have hSpine : Measurable spineReadout :=
    measurable_originalBlackKestenSpineReadout.comp measurable_subtype_coe
  have hKesten : ν.map spineReadout =
      Measure.infinitePi (fun _ : ℕ => originalBlackKestenRootAndSides) := by
    change ν.map (originalBlackKestenSpineReadout ∘ Subtype.val) = _
    rw [← Measure.map_map measurable_originalBlackKestenSpineReadout measurable_subtype_coe]
    exact original_halfType_blackKesten_identification S
  rw [← actual_complete_source_attachment_law S, ← hKesten]
  change ((infiniteCompleteDecorationLaw.prod ν).map (fun q => attachSource q.1 q.2)).map
    originalAreaRootKestenReadout = _
  rw [Measure.map_map measurable_originalAreaRootKestenReadout measurable_attachSource]
  change (infiniteCompleteDecorationLaw.prod ν).map (Prod.map id spineReadout) = _
  simp only [Measure.prod]
  rw [map_bind_eq _ _ _ Measurable.map_prodMk_left (measurable_id.prodMap hSpine)]
  congr 1
  funext d
  have hOld : Measurable (Prod.mk d : Spine (Real.pi / 2) → _) :=
    measurable_const.prodMk measurable_id
  have hNew : Measurable (Prod.mk d : (ℕ → OriginalBlackKestenDecoration) → _) :=
    measurable_const.prodMk measurable_id
  rw [Measure.map_map (measurable_id.prodMap hSpine) hOld, Measure.map_map hNew hSpine]
  rfl

/-- Y.3 on the actual ordinary half-type trajectory law constructed from its
full original finite cylinders. -/
theorem actual_strict_infiniteStarLaw_complete_blackKesten :
    (infiniteStarLaw
      ⟨SourceConstruction.strictLaw halfType, inferInstance,
        SourceConstruction.strictLaw_cylinders halfType⟩).map originalAreaRootKestenReadout =
      infiniteCompleteDecorationLaw.prod
        (Measure.infinitePi (fun _ : ℕ => originalBlackKestenRootAndSides)) :=
  actual_infiniteStarLaw_complete_blackKesten _


end WP.V5.Brownian.BC.RootSourceAttachment
