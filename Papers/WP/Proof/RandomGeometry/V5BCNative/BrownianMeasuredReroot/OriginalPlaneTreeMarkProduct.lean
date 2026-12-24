import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeMarkEnergy
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeLabelPath
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeNumericReadout
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCContinuousSpatialMeshTightness

/-! Disintegrate the marked odd bridge into a walk and its independent labels. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped unitInterval ENNReal

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark
open WP.V5.Brownian.BC WP.V5.Brownian.BC.OrdinaryOffspring OddBridge

variable {m : ℕ}

def sample (hm : 0 < m) (x : Marked m) : C(I, ℝ) :=
  planeLabelPath hm (scale m) ((vervaat m x.1).1, x.2)

theorem sample_zero (hm : 0 < m) (x : Marked m) :
    sample hm x spatialMeshTimeZero = 0 := by
  let q := ((vervaat m x.1).1, x.2)
  have he := planeLabelPath_grid hm (scale m) q 0 (Nat.zero_le _)
  have ht : (⟨(0 : ℕ) / ((2 * m : ℕ) : ℝ), by simp⟩ : I) = spatialMeshTimeZero :=
    Subtype.ext (by simp [spatialMeshTimeZero])
  rw [ht] at he
  let T := originalPlaneSpatialTree q
  have hn : 0 < (originalPlaneSpatialContour T 0).length := by
    unfold T
    rw [originalPlaneSpatialContour_duration]
    omega
  have h0 := planeSpatialContour_first_sourceLabel_zero T hn
  refine he.trans ?_
  let C := originalPlaneLabelledTreeContour hm q
  have hc : C.contour.label (C.contour.corner 0) = 0 := by
    change C.contour.label (C.contour.corner (⟨0, hn⟩ : PlaneSpatialRank T 0).val) = _
    rw [C.contour_corner_fin]
    exact h0
  rw [hc, Int.cast_zero, mul_zero]

theorem sample_law (n : ℕ) :
    ((uniformMarked (n + 1)).map (sample (Nat.succ_pos n))).toMeasure =
      (planeLabelPathLaw (scale (n + 1)) n : Measure C(I, ℝ)) := by
  change _ = ((uniformPlaneLabelledTree (n + 1)).map
    (planeLabelPath (Nat.succ_pos n) (scale (n + 1)))).toMeasure
  rw [← uniformMarked_tree, PMF.map_comp]
  rfl

def good (m : ℕ) (L : ℝ) : Set (Marked m) :=
  {x | x.1.rootedPath.1 ∈ actualMarkedArityMeshBounded L}

variable [MeasurableSpace (OddBridge m)] [MeasurableSingletonClass (OddBridge m)]

theorem joint_measure :
    (uniformMarked m).toMeasure =
      (OddBridge.uniform m).toMeasure.prod (PMF.uniformOfFintype (Fin m → Fin 3)).toMeasure := by
  apply Measure.ext_of_singleton
  rintro ⟨w, f⟩
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    ← singleton_prod_singleton, Measure.prod_prod,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), uniformMarked_apply]

theorem bad_walk_bound (L : ℝ) (hL : 0 < L) :
    (uniformMarked m).toMeasure (good m L)ᶜ ≤ ENNReal.ofReal (2 * 169 / L ^ 4) := by
  let A := {w : OddBridge m | w.rootedPath.1 ∉ actualMarkedArityMeshBounded L}
  have he : (good m L)ᶜ = A ×ˢ (univ : Set (Fin m → Fin 3)) := by
    ext x
    simp [good, A]
  rw [he, joint_measure, Measure.prod_prod, measure_univ, mul_one]
  exact path_mesh_tail m L hL

theorem tail_on_good {L : ℝ} {S : Set (Marked m)} {R : ℝ≥0∞}
    (hS : ∀ w : OddBridge m, w.rootedPath.1 ∈ actualMarkedArityMeshBounded L →
      (PMF.uniformOfFintype (Fin m → Fin 3)).toMeasure (Prod.mk w ⁻¹' S) ≤ R) :
    (uniformMarked m).toMeasure (good m L ∩ S) ≤ R := by
  rw [joint_measure, Measure.prod_apply (Set.to_countable _).measurableSet]
  apply le_trans _ (show (∫⁻ _w, R ∂(OddBridge.uniform m).toMeasure) ≤ R by simp)
  apply lintegral_mono
  intro w
  by_cases hw : w.rootedPath.1 ∈ actualMarkedArityMeshBounded L
  · exact (measure_mono (preimage_mono inter_subset_right)).trans (hS w hw)
  have he : Prod.mk w ⁻¹' (good m L ∩ S) = ∅ := by
    ext f
    simp [good, hw]
  simp [he]

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark
