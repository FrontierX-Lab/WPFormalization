import Papers.WP.Proof.Geometry.ActualFilledNormal.LocalAtlasBall

/-! Transport of the restricted actual filled area under a matching local map. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric MeasureTheory
open scoped UpperHalfPlane MatrixGroups NNReal Topology

namespace WP.V5.Spectral.ActualFilledNormal
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.MeasuredGeometry

/-- An isometry read on two closed balls preserves their restricted area
when it is read from a measure-preserving open map of the two buffers. -/
private theorem rooted_measured_ball_iso_of_open_map
    (X Y : ProperPointedMeasured)
    (e : OpenPartialHomeomorph X Y) (hRoot : e X.root = Y.root) (R : ℝ≥0)
    (hs : closedBall X.root (R:ℝ) ⊆ e.source) (ht : closedBall Y.root (R:ℝ) ⊆ e.target)
    (i : closedBall X.root (R:ℝ) ≃ᵢ closedBall Y.root (R:ℝ))
    (hApply : ∀ x, (i x : Y) = e x) (hInv : ∀ y, (i.symm y : X) = e.symm y)
    (hArea : (X.measure.restrict e.source).map (e : X → Y) = Y.measure.restrict e.target) :
    RootedMeasuredIsometry (closedBallSpace X.toPointedMeasured R)
      (closedBallSpace Y.toPointedMeasured R) := by
  let B := closedBallSpace X.toPointedMeasured R
  let E := closedBallSpace Y.toPointedMeasured R
  let s := closedBall X.root (R : ℝ)
  let t := closedBall Y.root (R : ℝ)
  let a : B → X := Subtype.val
  let b : E → Y := Subtype.val
  have hsMeas : MeasurableSet s := isClosed_closedBall.measurableSet
  have htMeas : MeasurableSet t := isClosed_closedBall.measurableSet
  have he : AEMeasurable (e : X → Y) (X.measure.restrict e.source) :=
    e.continuousOn.aemeasurable e.open_source.measurableSet
  have hB : (e : X → Y) ⁻¹' t =ᵐ[X.measure.restrict e.source] s := by
    filter_upwards [ae_restrict_mem (μ := X.measure) e.open_source.measurableSet] with z hz
    change (e z ∈ t) = (z ∈ s)
    apply propext
    constructor
    · intro h
      have hIn := (i.symm ⟨e z,h⟩).property
      change (i.symm ⟨e z,h⟩ : X) ∈ s at hIn
      rw [hInv, e.left_inv hz] at hIn
      exact hIn
    · intro h
      have hIn := (i ⟨z,h⟩).property
      change (i ⟨z,h⟩ : Y) ∈ t at hIn
      rwa [hApply] at hIn
  have hLocalArea : (X.measure.restrict s).map (e : X → Y) = Y.measure.restrict t := by
    have h := congrArg (fun μ : Measure Y => μ.restrict t) hArea
    change ((X.measure.restrict e.source).map (e : X → Y)).restrict t =
      (Y.measure.restrict e.target).restrict t at h
    rw [Measure.restrict_map_of_aemeasurable he htMeas,
      Measure.restrict_congr_set hB, Measure.restrict_restrict hsMeas,
      inter_eq_left.mpr hs, Measure.restrict_restrict htMeas, inter_eq_left.mpr ht] at h
    exact h
  let j : B ≃ᵢ E := i
  have hj : Measurable (j : B → E) := j.isometry.continuous.measurable
  have he' : AEMeasurable (e : X → Y) (X.measure.restrict s) :=
    he.mono_measure (Measure.restrict_mono hs le_rfl)
  refine ⟨j, Subtype.ext ((hApply B.root).trans hRoot), ?_⟩
  have haEmb : MeasurableEmbedding a := MeasurableEmbedding.subtype_coe hsMeas
  have hbEmb : MeasurableEmbedding b := MeasurableEmbedding.subtype_coe htMeas
  apply hbEmb.map_injective
  have ha : B.measure.map a = X.measure.restrict s := closedBallSpace_measure X.toPointedMeasured R
  have hb : E.measure.map b = Y.measure.restrict t := closedBallSpace_measure Y.toPointedMeasured R
  have hComp : b ∘ j = (e : X → Y) ∘ a := funext hApply
  have he'' : AEMeasurable (e : X → Y) (B.measure.map a) := ha ▸ he'
  calc
    (B.measure.map (j : B → E)).map b = B.measure.map (b ∘ j) := Measure.map_map hbEmb.measurable hj
    _ = B.measure.map ((e : X → Y) ∘ a) := congrArg (fun f=> B.measure.map f) hComp
    _ = (B.measure.map a).map (e : X → Y) := by
      ext U hU
      rw [Measure.map_apply_of_aemeasurable (he''.comp_measurable haEmb.measurable) hU,
        Measure.map_apply_of_aemeasurable he'' hU, haEmb.map_apply]
      rfl
    _ = E.measure.map b := by rw [ha,hb,hLocalArea]

section ArbitraryArea
variable (G H : Subgroup SL(2,ℝ))
  [DiscreteTopology G] [IsCancelSMul G ℍ] [DiscreteTopology H] [IsCancelSMul H ℍ]

/-- On the two original carriers of arbitrary area, a measured tensor
matching inside the original buffers identifies the exact filled balls. -/
theorem group_filled_atlas_closedBall_measured_isometry_of_buffers
    (p : FilledPoint G) (q : FilledPoint H)
    (e : OpenPartialHomeomorph (FilledPoint G) (FilledPoint H))
    (hRoot : e p = q) (hFwd : GroupFilledTensorPullback G H e)
    (hRev : GroupFilledTensorPullback H G e.symm) (R : ℝ≥0) {ρ : ℝ} (hρ : 0 < ρ) :
    let X := groupPointed G p
    let Y := groupPointed H q
    letI := groupMetric G
    letI := groupMetric H
    letI : MeasurableSpace (FilledPoint G) := X.measurable
    letI : MeasurableSpace (FilledPoint H) := Y.measurable
    Metric.ball p (3*(R:ℝ)+ρ) ⊆ e.source →
    Metric.ball q (3*(R:ℝ)+ρ) ⊆ e.target →
    (X.measure.restrict e.source).map e = Y.measure.restrict e.target →
    RootedMeasuredIsometry (closedBallSpace X.toPointedMeasured R)
      (closedBallSpace Y.toPointedMeasured R) := by
  intro X Y
  let := groupMetric G
  let := groupMetric H
  let : MeasurableSpace (FilledPoint G) := X.measurable
  let : MeasurableSpace (FilledPoint H) := Y.measurable
  intro hX hY hArea
  have hR : (R:ℝ) < 3*(R:ℝ)+ρ := by linarith [R.coe_nonneg]
  obtain ⟨i,hApply,hInv⟩ := group_filled_atlas_closedBall_isometry_of_buffers
    G H p q e hRoot hFwd hRev R hρ hX hY
  exact rooted_measured_ball_iso_of_open_map X Y e hRoot R
    ((closedBall_subset_ball hR).trans hX) ((closedBall_subset_ball hR).trans hY)
    i hApply hInv hArea

end ArbitraryArea

variable {Γ Δ : SurfaceGroup} {n m : ℕ}
  (C : LabelledCuspGeometry Γ n) (D : LabelledCuspGeometry Δ m)

local instance areaFirstDiscrete : DiscreteTopology C.lift.group := C.discrete
local instance areaFirstFree : IsCancelSMul C.lift.group ℍ := C.free
local instance areaSecondDiscrete : DiscreteTopology D.lift.group := D.discrete
local instance areaSecondFree : IsCancelSMul D.lift.group ℍ := D.free

/-- Local tensor and area transport on strict buffers determine the original
closed ball as a rooted metric-measure space, including its unnormalized area. -/
theorem filled_atlas_closedBall_measured_isometry_of_buffers
    (p : FilledPoint C.lift.group) (q : FilledPoint D.lift.group)
    (e : OpenPartialHomeomorph (FilledPoint C.lift.group) (FilledPoint D.lift.group))
    (hRoot : e p = q) (hFwd : FilledTensorPullback C D e)
    (hRev : FilledTensorPullback D C e.symm) (R : ℝ≥0) {ρ : ℝ} (hρ : 0 < ρ) :
    let X := sourcePointed C p
    let Y := sourcePointed D q
    letI : MetricSpace X := X.metric
    letI : MetricSpace Y := Y.metric
    letI : MeasurableSpace X := X.measurable
    letI : MeasurableSpace Y := Y.measurable
    Metric.ball X.root (3 * (R : ℝ) + ρ) ⊆ e.source →
    Metric.ball Y.root (3 * (R : ℝ) + ρ) ⊆ e.target →
    (X.measure.restrict e.source).map (e : X → Y) = Y.measure.restrict e.target →
    RootedMeasuredIsometry (closedBallSpace X.toPointedMeasured R)
      (closedBallSpace Y.toPointedMeasured R) := by
  intro X Y hX hY hArea
  let := X.metric
  let := Y.metric
  have hR : (R:ℝ) < 3*(R:ℝ)+ρ := by linarith [R.coe_nonneg]
  obtain ⟨i,hApply,hInv⟩ := filled_atlas_closedBall_isometry_of_buffers
    C D p q e hRoot hFwd hRev R hρ hX hY
  exact rooted_measured_ball_iso_of_open_map X Y e hRoot R
    ((closedBall_subset_ball hR).trans hX) ((closedBall_subset_ball hR).trans hY)
    i hApply hInv hArea

end WP.V5.Spectral.ActualFilledNormal
