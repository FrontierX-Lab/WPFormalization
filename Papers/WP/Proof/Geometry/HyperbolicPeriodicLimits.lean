import Papers.WP.Proof.Geometry.HyperbolicCayleyLimits
import Papers.WP.Proof.Geometry.HyperbolicCyclicCoordinates
import Mathlib.Topology.Instances.Real.Lemmas

noncomputable section
open scoped UpperHalfPlane MatrixGroups Topology
open Set Filter

namespace WP.Geometry.HyperbolicBoundary

open WP.Geometry.HyperbolicModel.Axial
open Classification CyclicCoordinates

variable (A : SL(2, ℝ)) (hA : 2 < |Matrix.trace A.val|)
    (G : C(ℝ, ℍ)) (hG : ∀ t : ℝ, G (t + 1) = A • G t)

/-- Subtracting the genuine linear height drift yields a continuous periodic
pair of coordinates for any actual equivariant curve. -/
def coordinateRemainder (t : ℝ) : ℝ × ℝ :=
  ((coordinates A hA (G t)).1,
    (coordinates A hA (G t)).2 - t * translationLength A)

include hG in
theorem coordinateRemainder_periodic : Function.Periodic (coordinateRemainder A hA G) 1 := by
  intro t
  unfold coordinateRemainder
  rw [hG, coordinates_smul]
  apply Prod.ext
  · rfl
  · dsimp only
    ring

theorem continuous_coordinateRemainder : Continuous (coordinateRemainder A hA G) :=
  (((coordinates A hA).continuous.comp G.continuous).fst).prodMk
    (((coordinates A hA).continuous.comp G.continuous).snd.sub
      (continuous_id.mul_const _))

include hG in
/-- Compactness of one period is derived from continuity and equivariance.
The bounds are not assumed as extra data of the original loop. -/
theorem exists_coordinate_bounds : ∃ C : ℝ,
    (∀ t : ℝ, |(coordinates A hA (G t)).1| ≤ C) ∧
    (∀ t : ℝ, |(coordinates A hA (G t)).2 - t * translationLength A| ≤ C) := by
  obtain ⟨C, hC⟩ := ((coordinateRemainder_periodic A hA G hG).isBounded_of_continuous
    one_ne_zero (continuous_coordinateRemainder A hA G)).exists_norm_le
  refine ⟨C, fun t => ?_, fun t => ?_⟩
  · exact (norm_fst_le (coordinateRemainder A hA G t)).trans (hC _ ⟨t, rfl⟩)
  · exact (norm_snd_le (coordinateRemainder A hA G t)).trans (hC _ ⟨t, rfl⟩)

include hG in
theorem coordinate_height_atTop :
    Tendsto (fun t : ℝ => (coordinates A hA (G t)).2) atTop atTop := by
  obtain ⟨C, _, hC⟩ := exists_coordinate_bounds A hA G hG
  have hlin : Tendsto (fun t : ℝ => -C + t * translationLength A) atTop atTop :=
    tendsto_atTop_add_const_left atTop (-C)
      (tendsto_id.atTop_mul_const (Classification.translationLength_pos A hA))
  apply tendsto_atTop_mono (fun t => ?_) hlin
  have h := (abs_le.mp (hC t)).1
  linarith only [h]

include hG in
theorem coordinate_height_atBot :
    Tendsto (fun t : ℝ => (coordinates A hA (G t)).2) atBot atBot := by
  obtain ⟨C, _, hC⟩ := exists_coordinate_bounds A hA G hG
  have hlin : Tendsto (fun t : ℝ => C + t * translationLength A) atBot atBot :=
    tendsto_atBot_add_const_left atBot C
      (tendsto_id.atBot_mul_const (Classification.translationLength_pos A hA))
  apply tendsto_atBot_mono (fun t => ?_) hlin
  have h := (abs_le.mp (hC t)).2
  linarith only [h]

/-- The actual normalization by the proved SL conjugator. -/
def normalizedCurve (t : ℝ) : ℍ := (conjugator A hA)⁻¹ • G t

include hG in
theorem normalizedCurve_im_atTop :
    Tendsto (fun t : ℝ => (normalizedCurve A hA G t).im) atTop atTop := by
  have he := Real.tendsto_exp_atTop.comp (coordinate_height_atTop A hA G hG)
  convert he using 1
  funext t
  exact (Real.exp_log (normalizedCurve A hA G t).im_pos).symm

include hG in
theorem normalizedCurve_im_atBot :
    Tendsto (fun t : ℝ => (normalizedCurve A hA G t).im) atBot (𝓝 0) := by
  have he := Real.tendsto_exp_atBot.comp (coordinate_height_atBot A hA G hG)
  convert he using 1
  funext t
  exact (Real.exp_log (normalizedCurve A hA G t).im_pos).symm

end WP.Geometry.HyperbolicBoundary
