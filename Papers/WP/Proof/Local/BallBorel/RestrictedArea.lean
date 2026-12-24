import Papers.WP.Proof.Local.BallBorel.BallIsometry

/-! The closed-ball natural map preserves the actual restricted quotient
area, obtained by comap along the full closed-ball inclusion. -/

noncomputable section
set_option backward.isDefEq.respectTransparency.types false
open Set Metric MeasureTheory Topology
open scoped UpperHalfPlane MatrixGroups NNReal
namespace WP.V5.Local.BallBorel
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Statements

@[fun_prop] theorem measurable_ballCoverMap (H Gamma : SurfaceGroup)
    (hHG : H.val.group ≤ Gamma.val.group) (r : ℝ) :
    Measurable (ballCoverMap H Gamma hHG r) :=
  ((measurable_subgroupProjection H Gamma hHG).comp measurable_subtype_coe).subtype_mk

/-- Literal area preservation on full ball carriers, including null geometry. -/
theorem ballCoverMap_area (C : QuotientClassicalGeometry)
    (H Gamma : SurfaceGroup) (hHG : H.val.group ≤ Gamma.val.group) (r : ℝ)
    (hshort : ∀ a ∈ Gamma.val.group, displacement a ≤ 4 * r → a ∈ H.val.group) :
    (ambientBallArea H r).map (ballCoverMap H Gamma hHG r) = ambientBallArea Gamma r := by
  have hH := measurableSet_ambientClosedBall C H r
  have hG := measurableSet_ambientClosedBall C Gamma r
  have hmeas := measurable_ballCoverMap H Gamma hHG r
  have hsurj := (ballCoverMap_bijective C H Gamma hHG r hshort).2
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply hmeas hs]
  change (area H).comap Subtype.val ((ballCoverMap H Gamma hHG r) ⁻¹' s) =
    (area Gamma).comap Subtype.val s
  rw [comap_subtype_coe_apply hH, comap_subtype_coe_apply hG]
  let t : Set (OrbitSurface H) :=
    Subtype.val '' ((ballCoverMap H Gamma hHG r) ⁻¹' s)
  have ht : MeasurableSet t :=
    (MeasurableEmbedding.subtype_coe hH).measurableSet_image.mpr (hs.preimage hmeas)
  have hball : t ⊆ ambientClosedBall H r := by
    rintro _ ⟨x, hx, rfl⟩
    exact x.property
  have himage : subgroupProjection H Gamma hHG '' t = Subtype.val '' s := by
    apply Set.Subset.antisymm
    · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨ballCoverMap H Gamma hHG r x, hx, rfl⟩
    · rintro _ ⟨y, hy, rfl⟩
      obtain ⟨x, rfl⟩ := hsurj y
      exact ⟨x.val, ⟨x, hy, rfl⟩, rfl⟩
  have ha := area_subgroupProjection_image C H Gamma hHG r hshort t ht hball
  rw [himage] at ha
  exact ha.symm

theorem ballCoverIsometry_area (C : QuotientClassicalGeometry)
    (H Gamma : SurfaceGroup) (hHG : H.val.group ≤ Gamma.val.group) (r : ℝ)
    (hshort : ∀ a ∈ Gamma.val.group, displacement a ≤ 4 * r → a ∈ H.val.group) :
    (ambientBallArea H r).map (ballCoverIsometry C H Gamma hHG r hshort) =
      ambientBallArea Gamma r :=
  ballCoverMap_area C H Gamma hHG r hshort

end WP.V5.Local.BallBorel
