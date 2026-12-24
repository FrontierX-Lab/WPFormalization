import Papers.WP.Proof.Geometry.ActualModifiedArea.PointedRootObservation
import Papers.WP.Proof.Geometry.ActualModifiedArea.SourceBounds
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! Verify the ordinary distributional conformal limit theorem on the
literal compact filled WP metric, area, and uniformly sampled roots. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal Manifold Topology BoundedContinuousFunction

universe u v w

namespace WP.V5.Spectral.ModifiedArea
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Spectral.FilledWeightCocycle WP.V5.Spectral.FilledWeightArea
open WP.V5.Spectral.ModifiedLocalModels WP.V5.Spectral.UniformInjectivity
open WP.V5.Spectral.SourceCuspFilling WP.V5.Spectral.ActualFilledNormal
open WP.V5.Geometry.ConformalNormal WP.V5.MeasuredGeometry
open WP.V5.Geometry.ConformalNormal.MetricConstruction

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {B : SourceBundle A hc}

/-- Exact NPS hypotheses on the WP spheres. Only the classical NPS result
at an arbitrary fixed curvature bound and the ordinary topological
identification of the actual filled sphere remain explicit. -/
theorem actual_wp_deterministic_filled_limit_parabolic
    (W : ClassicalWPSource B)
    (hNPS : ∀ K : ℝ, 0 < K → NPSUniformSphereGHPTargetAtBound K)
    (hSphere : ∀ (n : ℕ) (hs : WP.Stable 0 n) (X : G.Moduli 0 n (fun _ => 0)),
      let C := (W.typeData 0 n hs).sourceCusps X
      let := C.discrete
      let := C.free
      Nonempty (WP.Topology.StandardOrientable.PairModel (FilledWPSphere W hs X) ∅ 0 0))
    (hs : ∀ n : ℕ, WP.Stable 0 (n+3))
    (k : ℕ → ℕ) (X : ∀ i, G.Moduli 0 (k i+3) (fun _ => 0))
    (q : ProbabilityMeasure ProperGHP)
    (hVolume : Tendsto (fun i => wpModifiedArea W (hs (k i)) (X i)) atTop (𝓝 ⊤))
    (hWeak : Tendsto (fun i => wpUniformNewRootLaw W (by omega : 3 ≤ k i+3) (hs (k i))
      (wpFilledProperGHPObservation W (hs (k i)))
      (measurable_wpFilledProperGHPObservation W (hs (k i))) (X i)) atTop (𝓝 q)) :
    ∀ᵐ c ∂(q : Measure ProperGHP), ParabolicClass c := by
  let C (i : ℕ) := (W.typeData 0 (k i+3) (hs (k i))).sourceCusps (X i)
  let p (i : ℕ) : FilledWPSphere W (hs (k i)) (X i) :=
    let := (C i).discrete
    let := (C i).free
    oldPoint (C i).lift.group
      (WP.Geometry.HyperbolicModel.OrbitSurface.projection (C i).lift.group UpperHalfPlane.I)
  let M (i : ℕ) := sourcePointed (C i) (p i)
  let S (i : ℕ) := sourceGeometry (C i) (p i)
  have hCompact (i : ℕ) :
      @CompactSpace (M i).Carrier (M i).metric.toUniformSpace.toTopologicalSpace := by
    let := (C i).discrete
    let := (C i).free
    exact normal_source_filling_compact (C i)
  have hTopo (i : ℕ) : Nonempty
      (@WP.Topology.StandardOrientable.PairModel (M i).Carrier
        (M i).metric.toUniformSpace.toTopologicalSpace ∅ 0 0) :=
    hSphere (k i+3) (hs (k i)) (X i)
  have hFin (i : ℕ) : (M i).measure univ ≠ (⊤ : ℝ≥0∞) := by
    change wpModifiedArea W (hs (k i)) (X i) ≠ ⊤
    rw [wpModifiedArea_eq]
    exact modified_area_finite (C i)
  have hPos (i : ℕ) : 0 < (M i).measure univ := by
    change 0 < wpModifiedArea W (hs (k i)) (X i)
    have hm : 0 < ((k i+3 : ℕ) : ℝ) := by exact_mod_cast (show 0 < k i+3 by omega)
    exact (ENNReal.ofReal_pos.mpr (mul_pos capLowerMass_positive hm)).trans_le
      (wp_modified_area_lower W (hs (k i)) (X i))
  have hGrow : Tendsto (fun i => ((M i).measure univ).toReal) atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    let r := max 0 b
    have hr : ENNReal.ofReal r < ⊤ := ENNReal.ofReal_lt_top
    filter_upwards [hVolume.eventually (lt_mem_nhds hr)] with i hi
    have hz := ENNReal.toReal_mono (hFin i) hi.le
    rw [ENNReal.toReal_ofReal (le_max_left _ _)] at hz
    exact (le_max_right _ _).trans hz
  obtain ⟨K,hK,hCurv⟩ := actual_original_curvature_uniform
  obtain ⟨ε,hε,hInj⟩ := actual_uniform_global_injectivity
  refine hNPS K hK M S hCompact hTopo (fun i => measurable_reroot_toProperGHP (M i))
    (fun i => ⟨hPos i,hFin i⟩) ?_ ⟨ε,hε,?_⟩ hGrow q ?_
  · intro i j z
    let := (C i).discrete
    let := (C i).free
    intro hz
    exact hCurv _ _ (C i) (chartBase (C i) j) z hz
  · intro i
    exact hInj _ _ (C i)
  · intro f
    have hr (i : ℕ) := areaRootLaw_wpFilledProperGHPObservation W (hs (k i))
      (by omega : 3 ≤ k i+3) (X i) (p i)
    simp_rw [show ∀ i, areaRootLaw (M i) = _ from hr]
    exact ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hWeak f

/-- One pointed measured compact set contains every root of every
actual modified WP sphere, by the same uniform curvature and injectivity
bounds used in the NPS theorem. -/
theorem actual_wp_filled_spheres_in_compact_measured_class
    (hCompactness : UniformClosedSurfaceGHPCompactnessTarget)
    (W : ClassicalWPSource B) (hs : ∀ n : ℕ, WP.Stable 0 (n+3)) :
    ∃ J : Set ProperGHP, IsCompact J ∧
      ∀ k X p, wpFilledProperGHPObservation W (hs k) X p ∈ J := by
  obtain ⟨K,hK,hCurv⟩ := actual_original_curvature_uniform
  obtain ⟨ε,hε,hInj⟩ := actual_uniform_global_injectivity
  obtain ⟨J,hJ,hCover⟩ := hCompactness K ε hK hε
  refine ⟨J,hJ,?_⟩
  intro k X p
  let C := (W.typeData 0 (k+3) (hs k)).sourceCusps X
  let := C.discrete
  let := C.free
  exact hCover (sourcePointed C p) (sourceGeometry C p)
    (normal_source_filling_compact C)
    (fun j z hz => hCurv _ _ C (chartBase C j) z hz) (hInj _ _ C)

/-- The deterministic parabolic limit on the identical original filled
root law, with its metric and measurability proved inside the theorem. -/
theorem actual_wp_deterministic_filled_limit_parabolic_with_metric_dictionary
    (W : ClassicalWPSource B)
    (hNPS : ∀ K : ℝ, 0 < K → NPSUniformSphereGHPTargetAtBound K)
    (hSphere : ∀ (n : ℕ) (hs : WP.Stable 0 n) (X : G.Moduli 0 n (fun _ => 0)),
      let C := (W.typeData 0 n hs).sourceCusps X
      let := C.discrete
      let := C.free
      Nonempty (WP.Topology.StandardOrientable.PairModel (FilledWPSphere W hs X) ∅ 0 0))
    (hs : ∀ n : ℕ, WP.Stable 0 (n+3))
    (k : ℕ → ℕ) (X : ∀ i, G.Moduli 0 (k i+3) (fun _ => 0))
    (q : ProbabilityMeasure ProperGHP)
    (hVolume : Tendsto (fun i => wpModifiedArea W (hs (k i)) (X i)) atTop (𝓝 ⊤)) :
    ∃ h : SmoothCompactMetricTarget,
    ∃ hRead : ∀ i, MeasurableFilledState W (hs (k i))
        (wpFilledProperGHPObservationWithMetricDictionary W (hs (k i)) h),
      Tendsto (fun i => wpUniformNewRootLaw W (by omega : 3 ≤ k i+3) (hs (k i))
        (wpFilledProperGHPObservationWithMetricDictionary W (hs (k i)) h) (hRead i) (X i))
        atTop (𝓝 q) →
      ∀ᵐ c ∂(q : Measure ProperGHP), ParabolicClass c :=
  ⟨Classical.smooth_compact_metric_dictionary,
    fun i => measurable_wpFilledProperGHPObservation W (hs (k i)),
    actual_wp_deterministic_filled_limit_parabolic W hNPS hSphere hs k X q hVolume⟩

/-- A single compact class for all original filled spheres and all their roots. -/
theorem actual_wp_filled_spheres_in_compact_measured_class_with_metric_dictionary
    (hCompactness : UniformClosedSurfaceGHPCompactnessTarget)
    (W : ClassicalWPSource B) (hs : ∀ n : ℕ, WP.Stable 0 (n+3)) :
    ∃ h : SmoothCompactMetricTarget,
    ∃ J : Set ProperGHP, IsCompact J ∧
      ∀ k X p, wpFilledProperGHPObservationWithMetricDictionary W (hs k) h X p ∈ J :=
  ⟨Classical.smooth_compact_metric_dictionary,
    actual_wp_filled_spheres_in_compact_measured_class hCompactness W hs⟩

end WP.V5.Spectral.ModifiedArea
