import Papers.WP.Proof.Geometry.ActualFilledNormal.LocalAtlasPath
import Papers.WP.Proof.Geometry.ActualFilledNormal.BallBuffer

/-! Exact ambient distances on actual rooted filled balls can be compared
using chart and tensor data only inside the two strict path buffers. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
open Set Filter Metric
open scoped UpperHalfPlane MatrixGroups ENNReal NNReal Topology

namespace WP.V5.Spectral.ActualFilledNormal
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Spectral.FilledWeightCocycle
open WP.V5.Geometry.ConformalNormal WP.V5.Geometry.ConformalNormal.MetricConstruction
open WP.V5.MeasuredGeometry

/-- Two local nonexpansion bounds construct the exact inverse isometry
when they apply to the two original closed balls. -/
private theorem closedBall_iso_of_local_distance_bounds {X Y : Type*}
    [MetricSpace X] [MetricSpace Y] (p : X) (q : Y)
    (e : OpenPartialHomeomorph X Y) (hRoot : e p = q) (R : ℝ≥0)
    (hX : closedBall p (R:ℝ) ⊆ e.source) (hY : closedBall q (R:ℝ) ⊆ e.target)
    (hDf : ∀ x ∈ closedBall p (R:ℝ), ∀ y ∈ closedBall p (R:ℝ), dist (e x) (e y) ≤ dist x y)
    (hDr : ∀ x ∈ closedBall q (R:ℝ), ∀ y ∈ closedBall q (R:ℝ), dist (e.symm x) (e.symm y) ≤ dist x y) :
    ∃ i : closedBall p (R:ℝ) ≃ᵢ closedBall q (R:ℝ),
      (∀ x, (i x : Y) = e x) ∧ (∀ y, (i.symm y : X) = e.symm y) := by
  have hP : p ∈ Metric.closedBall p (R : ℝ) := by simp
  have hQ : q ∈ Metric.closedBall q (R : ℝ) := by simp
  have hRoot' : e.symm q = p := by
    rw [← hRoot]
    exact e.left_inv (hX hP)
  have hMap (x : X) (hx : x ∈ closedBall p (R : ℝ)) :
      (e x : Y) ∈ closedBall q (R : ℝ) := by
    apply mem_closedBall.mpr
    have h := hDf x hx p hP
    change dist (e x : Y) (e p : Y) ≤ dist x p at h
    rw [hRoot] at h
    exact h.trans (mem_closedBall.mp hx)
  have hInv (y : Y) (hy : y ∈ closedBall q (R : ℝ)) :
      (e.symm y : X) ∈ closedBall p (R : ℝ) := by
    apply mem_closedBall.mpr
    have h := hDr y hy q hQ
    change dist (e.symm y : X) (e.symm q : X) ≤ dist y q at h
    rw [hRoot'] at h
    exact h.trans (mem_closedBall.mp hy)
  let i : Metric.closedBall p (R : ℝ) ≃ Metric.closedBall q (R : ℝ) :=
    { toFun := fun x => ⟨e x, hMap x x.property⟩
      invFun := fun y => ⟨e.symm y, hInv y y.property⟩
      left_inv := fun x => Subtype.ext (e.left_inv (hX x.property))
      right_inv := fun y => Subtype.ext (e.right_inv (hY y.property)) }
  have hIso : Isometry i := Isometry.of_dist_eq (fun x y => by
    apply le_antisymm (hDf x x.property y y.property)
    have h := hDr (i x) (i x).property (i y) (i y).property
    change dist (e.symm (e x) : X) (e.symm (e y) : X) ≤ dist (i x) (i y) at h
    rwa [e.left_inv (hX x.property), e.left_inv (hX y.property)] at h)
  exact ⟨⟨i,hIso⟩, fun _ => rfl, fun _ => rfl⟩

section ArbitraryArea
variable (G H : Subgroup SL(2, ℝ))
  [DiscreteTopology G] [IsCancelSMul G ℍ] [DiscreteTopology H] [IsCancelSMul H ℍ]

/-- Pointwise differentiability in the actual filled charts and preservation
of the actual weighted real tangent norm on the map's source. -/
def GroupFilledTensorPullback
    (e : OpenPartialHomeomorph (FilledPoint G) (FilledPoint H)) : Prop :=
  ∀ x ∈ e.source,
    DifferentiableAt ℝ (groupFilledLocalCoordinateMap G H e x) (chartAt ℂ x x) ∧
    ∀ v : ℂ,
      Real.sqrt (groupPointCoefficient H (e x) (chartAt ℂ (e x) (e x))) *
          ‖fderiv ℝ (groupFilledLocalCoordinateMap G H e x) (chartAt ℂ x x) v‖ =
        Real.sqrt (groupPointCoefficient G x (chartAt ℂ x x)) * ‖v‖

/-- The forward map is distance nonincreasing for all pairs in the actual
closed ball once its source contains the strict physical path buffer. -/
theorem group_filled_atlas_dist_le_of_buffer
    (p : FilledPoint G)
    (e : OpenPartialHomeomorph (FilledPoint G) (FilledPoint H))
    (hTensor : GroupFilledTensorPullback G H e) {R ρ : ℝ} (hρ : 0 < ρ) :
    letI := groupMetric G
    letI := groupMetric H
    Metric.ball p (3 * R + ρ) ⊆ e.source →
    ∀ x ∈ Metric.closedBall p R, ∀ y ∈ Metric.closedBall p R,
      dist (e x) (e y) ≤ dist x y := by
  let := groupMetric G
  let := groupMetric H
  intro hInside x hx y hy
  let X := groupPointed G p
  apply le_of_forall_pos_le_add
  intro ε hε
  let η := min ε ρ
  have hη : 0 < η := lt_min hε hρ
  obtain ⟨γ, hγ, h0, h1, hLen, hTrace⟩ :=
    exists_short_curve_in_original_buffer X (groupConformalRealization G p)
      p x y (mem_closedBall.mp hx) (mem_closedBall.mp hy) hη
  have hTrace' : MapsTo γ (Icc (0 : ℝ) 1) e.source := hTrace.mono_right
    ((ball_subset_ball (add_le_add_right (min_le_right ε ρ) _)).trans hInside)
  have hd := group_filled_local_atlas_path_dist_le_length G H e
    (fun z hz => (hTensor z hz).1) (fun z hz => (hTensor z hz).2) γ hγ hTrace'
  rw [h0,h1,← groupMetric_edist H,edist_dist] at hd
  have hLt : dist (e x) (e y) < dist x y + η :=
    (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp (hd.trans_lt hLen)
  exact hLt.le.trans (add_le_add_right (min_le_left ε ρ) _)

/-- Two true filled charts carrying the same tensor on strict buffers
induce a rooted isometry of the original balls with their ambient distances. -/
theorem group_filled_atlas_closedBall_isometry_of_buffers
    (p : FilledPoint G) (q : FilledPoint H)
    (e : OpenPartialHomeomorph (FilledPoint G) (FilledPoint H))
    (hRoot : e p = q) (hFwd : GroupFilledTensorPullback G H e)
    (hRev : GroupFilledTensorPullback H G e.symm) (R : ℝ≥0) {ρ : ℝ} (hρ : 0 < ρ) :
    letI := groupMetric G
    letI := groupMetric H
    Metric.ball p (3 * (R : ℝ) + ρ) ⊆ e.source →
    Metric.ball q (3 * (R : ℝ) + ρ) ⊆ e.target →
    ∃ i : Metric.closedBall p (R : ℝ) ≃ᵢ Metric.closedBall q (R : ℝ),
      (∀ x, (i x : FilledPoint H) = e x) ∧ (∀ y, (i.symm y : FilledPoint G) = e.symm y) := by
  let := groupMetric G
  let := groupMetric H
  intro hX hY
  have hRadius : (R:ℝ) < 3*(R:ℝ)+ρ := by linarith [R.coe_nonneg]
  exact closedBall_iso_of_local_distance_bounds p q e hRoot R
    ((closedBall_subset_ball hRadius).trans hX) ((closedBall_subset_ball hRadius).trans hY)
    (group_filled_atlas_dist_le_of_buffer G H p e hFwd hρ hX)
    (group_filled_atlas_dist_le_of_buffer H G q e.symm hRev hρ hY)

end ArbitraryArea

variable {Γ Δ : SurfaceGroup} {n m : ℕ}
  (C : LabelledCuspGeometry Γ n) (D : LabelledCuspGeometry Δ m)

local instance ballFirstDiscrete : DiscreteTopology C.lift.group := C.discrete
local instance ballFirstFree : IsCancelSMul C.lift.group ℍ := C.free
local instance ballSecondDiscrete : DiscreteTopology D.lift.group := D.discrete
local instance ballSecondFree : IsCancelSMul D.lift.group ℍ := D.free

/-- Pointwise differentiability in the actual filled charts and preservation
of the actual weighted real tangent norm on the map's source. -/
def FilledTensorPullback
    (e : OpenPartialHomeomorph (FilledPoint C.lift.group) (FilledPoint D.lift.group)) : Prop :=
  ∀ x ∈ e.source,
    DifferentiableAt ℝ (filledLocalCoordinateMap C D e x) (chartAt ℂ x x) ∧
    ∀ v : ℂ,
      Real.sqrt (pointCoefficient D (e x) (chartAt ℂ (e x) (e x))) *
          ‖fderiv ℝ (filledLocalCoordinateMap C D e x) (chartAt ℂ x x) v‖ =
        Real.sqrt (pointCoefficient C x (chartAt ℂ x x)) * ‖v‖

/-- The forward map is distance nonincreasing for all pairs in the actual
closed ball once its source contains the strict physical path buffer. -/
theorem filled_atlas_dist_le_of_buffer
    (p : FilledPoint C.lift.group) (q : FilledPoint D.lift.group)
    (e : OpenPartialHomeomorph (FilledPoint C.lift.group) (FilledPoint D.lift.group))
    (hTensor : FilledTensorPullback C D e) {R ρ : ℝ} (hρ : 0 < ρ) :
    let X := sourcePointed C p
    let Y := sourcePointed D q
    letI : MetricSpace X := X.metric
    letI : MetricSpace Y := Y.metric
    Metric.ball X.root (3 * R + ρ) ⊆ e.source →
    ∀ x ∈ Metric.closedBall X.root R, ∀ y ∈ Metric.closedBall X.root R,
      dist (e x : Y) (e y : Y) ≤ dist x y := by
  intro X Y hInside x hx y hy
  let := X.metric
  let := Y.metric
  apply le_of_forall_pos_le_add
  intro ε hε
  let η := min ε ρ
  have hη : 0 < η := lt_min hε hρ
  obtain ⟨γ, hγ, h0, h1, hLen, hTrace⟩ :=
    exists_short_curve_in_original_buffer X (sourceGeometry C p).toConformalRealization
      X.root x y (mem_closedBall.mp hx) (mem_closedBall.mp hy) hη
  have hTrace' : MapsTo γ (Icc (0 : ℝ) 1) e.source := hTrace.mono_right
    ((ball_subset_ball (add_le_add_right (min_le_right ε ρ) _)).trans hInside)
  have hd := filled_local_atlas_path_dist_le_length C D e
    (fun z hz => (hTensor z hz).1) (fun z hz => (hTensor z hz).2) q γ hγ hTrace'
  rw [h0, h1] at hd
  have hLt : dist (e x : Y) (e y : Y) < dist x y + η :=
    (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp (hd.trans_lt hLen)
  exact hLt.le.trans (add_le_add_right (min_le_left ε ρ) _)

/-- Two true filled charts carrying the same tensor on strict buffers
induce a rooted isometry of the original balls with their ambient distances. -/
theorem filled_atlas_closedBall_isometry_of_buffers
    (p : FilledPoint C.lift.group) (q : FilledPoint D.lift.group)
    (e : OpenPartialHomeomorph (FilledPoint C.lift.group) (FilledPoint D.lift.group))
    (hRoot : e p = q) (hFwd : FilledTensorPullback C D e)
    (hRev : FilledTensorPullback D C e.symm) (R : ℝ≥0) {ρ : ℝ} (hρ : 0 < ρ) :
    let X := sourcePointed C p
    let Y := sourcePointed D q
    letI : MetricSpace X := X.metric
    letI : MetricSpace Y := Y.metric
    Metric.ball X.root (3 * (R : ℝ) + ρ) ⊆ e.source →
    Metric.ball Y.root (3 * (R : ℝ) + ρ) ⊆ e.target →
    ∃ i : Metric.closedBall X.root (R : ℝ) ≃ᵢ Metric.closedBall Y.root (R : ℝ),
      (∀ x, (i x : Y) = e x) ∧ (∀ y, (i.symm y : X) = e.symm y) := by
  intro X Y hX hY
  let := X.metric
  let := Y.metric
  have hRadius : (R:ℝ) < 3*(R:ℝ)+ρ := by linarith [R.coe_nonneg]
  exact closedBall_iso_of_local_distance_bounds p q e hRoot R
    ((closedBall_subset_ball hRadius).trans hX) ((closedBall_subset_ball hRadius).trans hY)
    (filled_atlas_dist_le_of_buffer C D p q e hFwd hρ hX)
    (filled_atlas_dist_le_of_buffer D C q p e.symm hRev hρ hY)

end WP.V5.Spectral.ActualFilledNormal
