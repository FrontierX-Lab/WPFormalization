import Papers.WP.Proof.Topology.Clutching.CircleLiftWinding
import Papers.WP.Proof.Geometry.MarkedCotangentCurvature

noncomputable section
namespace WP.Geometry.MarkedClutching
open ProjectiveNodal ProjectiveLineBundle MarkedFubiniStudy
open Bundle Set Topology
open scoped ContDiff Manifold unitInterval

/-- The true finite-to-infinity coordinate change on the actual marked fiber. -/
lemma marked_FS_finite_transition (a : Fin 4) (z : ℂ) (hz : z ≠ 0)
    (α : MarkedCotangent a (z:PLine)) :
    markedFSChartCoordinate a true (z:PLine) (finite_nonzero_mem_inverse_chart z hz) α =
      markedFSChartCoordinate a false (z:PLine) (finite_mem_chart z) α / z :=
  hyperplane_finite_transition z hz _

/-- The actual infinite frame has the opposite transition direction to its coordinate function:
`e_infinity = z e_zero`, while `c_infinity = c_zero/z`. -/
lemma marked_FS_frame_transition (a : Fin 4) (z : ℂ) (hz : z ≠ 0) :
    (markedFSChartCoordinate a true (z:PLine) (finite_nonzero_mem_inverse_chart z hz)).symm 1 =
      z • (markedFSChartCoordinate a false (z:PLine) (finite_mem_chart z)).symm 1 := by
  apply (markedFSChartCoordinate a true (z:PLine)
    (finite_nonzero_mem_inverse_chart z hz)).injective
  rw [ContinuousLinearEquiv.apply_symm_apply,
    (markedFSChartCoordinate a true (z:PLine)
      (finite_nonzero_mem_inverse_chart z hz)).map_smul z _,
    marked_FS_finite_transition a z hz,
    ContinuousLinearEquiv.apply_symm_apply,smul_eq_mul]
  field_simp [hz]

/-- The actual coefficient transition evaluated on the genuine finite unit frame. -/
def coordinateTransition (a : Fin 4) (z : ℂ) : ℂ :=
  if hz : z ≠ 0 then
    markedFSChartCoordinate a true (z:PLine) (finite_nonzero_mem_inverse_chart z hz)
      ((markedFSChartCoordinate a false (z:PLine) (finite_mem_chart z)).symm 1)
  else 0

/-- The actual infinite unit frame expressed in the finite chart. -/
def frameTransition (a : Fin 4) (z : ℂ) : ℂ :=
  if hz : z ≠ 0 then
    markedFSChartCoordinate a false (z:PLine) (finite_mem_chart z)
      ((markedFSChartCoordinate a true (z:PLine) (finite_nonzero_mem_inverse_chart z hz)).symm 1)
  else 0

lemma coordinateTransition_eq (a : Fin 4) (z : ℂ) : coordinateTransition a z = z⁻¹ := by
  classical
  by_cases hz : z ≠ 0
  · rw [coordinateTransition,dite_eq_left hz,marked_FS_finite_transition a z hz,
      ContinuousLinearEquiv.apply_symm_apply,one_div]
  · simp [coordinateTransition,not_ne_iff.mp hz]

lemma frameTransition_eq (a : Fin 4) (z : ℂ) : frameTransition a z = z := by
  classical
  by_cases hz : z ≠ 0
  · rw [frameTransition,dite_eq_left hz,marked_FS_frame_transition a z hz,
      (markedFSChartCoordinate a false (z:PLine) (finite_mem_chart z)).map_smul z _,
      ContinuousLinearEquiv.apply_symm_apply,smul_eq_mul,mul_one]
  · simp [frameTransition,not_ne_iff.mp hz]

/-- The genuine coordinate clutching map on the equatorial circle. -/
def coordinateCircle (a : Fin 4) : C(Circle,Circle) where
  toFun z := ⟨coordinateTransition a z, by simpa only [coordinateTransition_eq,Circle.coe_inv] using (z⁻¹).property⟩
  continuous_toFun := by
    have he : (fun z : Circle =>
      (⟨coordinateTransition a z, by simpa only [coordinateTransition_eq,Circle.coe_inv] using (z⁻¹).property⟩ : Circle)) =
        (fun z => z⁻¹) := by
      funext z
      apply Subtype.ext
      simp [coordinateTransition_eq]
    rw [he]
    exact continuous_inv

/-- The genuine frame clutching map on the same equator. -/
def frameCircle (a : Fin 4) : C(Circle,Circle) where
  toFun z := ⟨frameTransition a z, by simpa only [frameTransition_eq] using z.property⟩
  continuous_toFun := by
    have he : (fun z : Circle =>
      (⟨frameTransition a z, by simpa only [frameTransition_eq] using z.property⟩ : Circle)) = id := by
      funext z
      apply Subtype.ext
      exact frameTransition_eq a z
    rw [he]
    exact continuous_id

lemma coordinateCircle_apply (a : Fin 4) (z : Circle) : coordinateCircle a z = z⁻¹ := by
  apply Subtype.ext
  exact coordinateTransition_eq a z

lemma frameCircle_apply (a : Fin 4) (z : Circle) : frameCircle a z = z := by
  apply Subtype.ext
  exact frameTransition_eq a z

/-- One traversal of the positively oriented actual equator through the coordinate transition. -/
def coordinateLoop (a : Fin 4) : Path (1 : Circle) 1 where
  toFun t := coordinateCircle a (WP.CircleLift.turnLoop 1 t)
  continuous_toFun := (coordinateCircle a).continuous.comp (WP.CircleLift.turnLoop 1).continuous
  source' := by rw [Path.source,coordinateCircle_apply,inv_one]
  target' := by rw [Path.target,coordinateCircle_apply,inv_one]

def frameLoop (a : Fin 4) : Path (1 : Circle) 1 where
  toFun t := frameCircle a (WP.CircleLift.turnLoop 1 t)
  continuous_toFun := (frameCircle a).continuous.comp (WP.CircleLift.turnLoop 1).continuous
  source' := by rw [Path.source,frameCircle_apply]
  target' := by rw [Path.target,frameCircle_apply]

lemma coordinateLoop_eq (a : Fin 4) : coordinateLoop a = WP.CircleLift.turnLoop (-1) := by
  apply Path.ext
  funext t
  exact (coordinateCircle_apply a _).trans (WP.CircleLift.turnLoop_inverse 1 t).symm

lemma frameLoop_eq (a : Fin 4) : frameLoop a = WP.CircleLift.turnLoop 1 := by
  apply Path.ext
  funext t
  exact frameCircle_apply a _

lemma coordinate_winding (a : Fin 4) : WP.CircleLift.winding (coordinateLoop a) = -1 := by
  rw [coordinateLoop_eq,WP.CircleLift.winding_turnLoop]

lemma frame_winding (a : Fin 4) : WP.CircleLift.winding (frameLoop a) = 1 := by
  rw [frameLoop_eq,WP.CircleLift.winding_turnLoop]

lemma frameLoop_not_nullhomotopic (a : Fin 4) :
    ¬(frameLoop a).Homotopic (Path.refl 1) := by
  apply WP.CircleLift.not_homotopic_refl_of_winding_ne_zero
  rw [frame_winding]
  norm_num

lemma coordinateLoop_not_nullhomotopic (a : Fin 4) :
    ¬(coordinateLoop a).Homotopic (Path.refl 1) := by
  apply WP.CircleLift.not_homotopic_refl_of_winding_ne_zero
  rw [coordinate_winding]
  norm_num

end WP.Geometry.MarkedClutching
