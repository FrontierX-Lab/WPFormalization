import Papers.WP.Proof.RandomGeometry.V5BCNative.PhysicalContourOppositeOrder
import Mathlib.MeasureTheory.Constructions.UnitInterval

/-! Opposite reading of a fixed finite-contour coupling preserves uniform
area time and composes the same metric correspondence with both clocks. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory
open scoped unitInterval Topology

namespace WP.V5.Brownian.BC

/-- The reversed pair of times for the same continuous proxy metric. -/
def reverseContourPairClock (d : C(I × I,ℝ)) : C(I × I,ℝ) :=
  d.comp ⟨fun p => (unitInterval.symm p.1,unitInterval.symm p.2),
    (unitInterval.continuous_symm.comp continuous_fst).prodMk
      (unitInterval.continuous_symm.comp continuous_snd)⟩

theorem reverseContourPairClock_isometry : Isometry reverseContourPairClock := by
  apply Isometry.of_dist_eq
  intro f g
  apply le_antisymm
  · apply (ContinuousMap.dist_le dist_nonneg).mpr
    intro p
    exact ContinuousMap.dist_apply_le_dist (unitInterval.symm p.1,unitInterval.symm p.2)
  · apply (ContinuousMap.dist_le dist_nonneg).mpr
    intro p
    have h := ContinuousMap.dist_apply_le_dist
      (f:=reverseContourPairClock f) (g:=reverseContourPairClock g)
      (unitInterval.symm p.1,unitInterval.symm p.2)
    simpa [reverseContourPairClock,unitInterval.symm_symm] using h

/-- Joint uniform coupled convergence of the original contour path and
proxy pseudometric is preserved by reading both in the opposite order. -/
theorem tendsto_original_contour_metric_coupling_reverse {X : Type*} {l : Filter X}
    (H : X → C(I,ℝ)) (d : X → C(I × I,ℝ))
    (h : C(I,ℝ)) (D : C(I × I,ℝ))
    (hJoint : Tendsto (fun x => (H x,d x)) l (𝓝 (h,D))) :
    Tendsto (fun x => (reverseContourClock (H x),reverseContourPairClock (d x))) l
      (𝓝 (reverseContourClock h,reverseContourPairClock D)) := by
  have hF : Continuous (fun p : C(I,ℝ) × C(I × I,ℝ) =>
      (reverseContourClock p.1,reverseContourPairClock p.2)) :=
    (reverseContourClock_isometry.continuous.comp continuous_fst).prodMk
      (reverseContourPairClock_isometry.continuous.comp continuous_snd)
  exact hF.continuousAt.tendsto.comp hJoint

/-- The opposite clock pushes the same uniform area time onto the same
measured quotient. This applies to the original Brownian quotient map. -/
theorem uniform_area_time_reverse_pushforward {Y : Type*} [MeasurableSpace Y]
    (p : I → Y) (hp : Measurable p) :
    (volume : Measure I).map (p ∘ unitInterval.symm) = volume.map p := by
  rw [←Measure.map_map hp unitInterval.measurable_symm,
    unitInterval.measurePreserving_symm.map_eq]

/-- Reversal carries a fixed pair of terminal times to the swapped
original endpoints and preserves the values used in the coupling. -/
theorem reverseContourPairClock_at_endpoints (d : C(I × I,ℝ)) :
    reverseContourPairClock d (0,1) = d (1,0) ∧
      reverseContourPairClock d (1,0) = d (0,1) := by
  simp [reverseContourPairClock]

end WP.V5.Brownian.BC
