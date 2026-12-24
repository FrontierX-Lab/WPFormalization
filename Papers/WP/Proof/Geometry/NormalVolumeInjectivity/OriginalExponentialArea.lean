import Papers.WP.Proof.Geometry.ConformalMetricConstruction.NormalCoordinates.NormalAreaComparison
import Papers.WP.Proof.Geometry.NormalVolumeInjectivity.AreaSheetMultiplicity
import Papers.WP.Proof.Geometry.NormalVolumeInjectivity.CGTModelArea
import Papers.WP.Proof.Geometry.NormalVolumeInjectivity.SharpOriginalExponential
import Mathlib.Topology.Compactness.Lindelof

/-! Volume comparison for the actual original exponential, with the
multiplicity counted by distinct original velocities. -/

noncomputable section
set_option autoImplicit false
open Filter Function MeasureTheory Metric Set
open scoped ContDiff ENNReal Manifold Topology

namespace WP.V5.Geometry.ConformalNormal.VolumeInjectivity

open MetricConstruction

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [T2Space M] [CompactSpace M]
  [IsManifold 𝓘(ℂ, ℂ) ω M] [MeasurableSpace M] [BorelSpace M]
  {A : CountableAtlas M} (w : AtlasWeight M A)

/-- Partition a sub-conjugate original velocity disk into measurable sheets.
Every sheet has an injective original exponential and lies over one original
conformal chart. -/
private theorem exists_original_exponential_area_sheets (hw : SmoothWeight M w)
    (hComplete : GeodesicallyComplete w) {K R : ℝ} (hK : 0 < K) (hR : 0 < R)
    (hThreshold : Real.sqrt K * R < Real.pi)
    (hCurv : ∀ q, |gaussianCurvature w q| ≤ K) (p : M) :
    ∃ D : ℕ → Set ℂ, ∃ i : ℕ → ℕ, (⋃ n, D n) = tangentBall w p R ∧
      Pairwise (Disjoint on D) ∧ (∀ n, MeasurableSet (D n)) ∧
      ∀ n, MeasurableSet (exponential w p '' D n) ∧
        exponential w p '' D n ⊆ (A.chart (i n)).source ∧ InjOn (exponential w p) (D n) := by
  classical
  let E := exponential w p
  let B : Set ℂ := tangentBall w p R
  have hB : IsOpen B := (tangentBall w p R).isOpen
  have hB0 : (0 : ℂ) ∈ B := by
    change 0 ∈ (tangentBall w p R : Set ℂ)
    rwa [mem_tangentBall_iff_physical_norm, norm_zero, mul_zero]
  let _ : Nonempty B := ⟨⟨0, hB0⟩⟩
  have hLoc := original_exponential_isLocalHomeomorphOn w hw hComplete hK hCurv p
  have hLocB (x : B) : ∃ e : OpenPartialHomeomorph ℂ M, (x : ℂ) ∈ e.source ∧ E = e :=
    hLoc x ((mul_lt_mul_of_pos_left ((mem_tangentBall_iff_physical_norm w p R x).mp x.2)
      (Real.sqrt_pos.mpr hK)).trans hThreshold)
  choose e he hEq using hLocB
  let i₀ (x : B) := chartIndex A (E x)
  let U (x : B) := (e x).source ∩ E ⁻¹' (A.chart (i₀ x)).source
  have hUOpen (x : B) : IsOpen (U x) := (e x).open_source.inter
    ((A.chart (i₀ x)).open_source.preimage (continuous_original_exponential w hw p))
  have hUB : B ⊆ ⋃ x : B, U x := fun x hx =>
    mem_iUnion.mpr ⟨⟨x, hx⟩, he ⟨x, hx⟩, chartIndex_mem A (E x)⟩
  obtain ⟨a, ha⟩ := (HereditarilyLindelofSpace.isLindelof B).indexed_countable_subcover U hUOpen hUB
  let W (n : ℕ) := B ∩ U (a n)
  let D := disjointed W
  have hDm (n : ℕ) : MeasurableSet (D n) :=
    MeasurableSet.disjointed (fun j => (hB.inter (hUOpen (a j))).measurableSet) n
  have hDW (n : ℕ) : D n ⊆ W n := disjointed_subset W n
  have hD : (⋃ n, D n) = B := by
    rw [iUnion_disjointed]
    exact Subset.antisymm (iUnion_subset fun _ => inter_subset_left)
      (fun x hx => let ⟨n, hn⟩ := mem_iUnion.mp (ha hx); mem_iUnion.mpr ⟨n, hx, hn⟩)
  refine ⟨D, i₀ ∘ a, hD, disjoint_disjointed W, hDm, fun n => ⟨?_, ?_, ?_⟩⟩
  · let g := e (a n)
    let S : Set g.source := ((↑) : g.source → ℂ) ⁻¹' D n
    have hS : MeasurableSet S := (hDm n).preimage measurable_subtype_coe
    have hG : MeasurableEmbedding (g.source.domRestrict g) :=
      g.isOpenEmbedding_restrict.measurableEmbedding
    have hImage : E '' D n = (g.source.domRestrict g) '' S := by
      ext q
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨⟨x, (hDW n hx).2.1⟩, hx, (congrFun (hEq (a n)) x).symm⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x, hx, congrFun (hEq (a n)) x⟩
    rw [hImage]
    exact hG.measurableSet_image.mpr hS
  · rintro _ ⟨x, hx, rfl⟩
    exact (hDW n hx).2.2
  · change InjOn E (D n)
    rw [hEq (a n)]
    exact (e (a n)).injOn.mono (fun _ hx => (hDW n hx).2.1)

/-- If every point of an original measurable set has at least `N` distinct
preimages in the physical velocity disk, its original area times `N`
is bounded by the exact hyperbolic model area. -/
theorem area_mul_le_negativeModelDiskArea_of_original_exponential_preimages
    (hw : SmoothWeight M w) (hComplete : GeodesicallyComplete w)
    {K R : ℝ} (hK : 0 < K) (hR : 0 < R) (hThreshold : Real.sqrt K * R < Real.pi)
    (hCurv : ∀ q, |gaussianCurvature w q| ≤ K) (p : M) {V : Set M} (hV : MeasurableSet V) (N : ℕ)
    (hPre : ∀ q ∈ V, ∃ x : Fin N → ℂ, Injective x ∧
      (∀ j, x j ∈ (tangentBall w p R : Set ℂ)) ∧ ∀ j, exponential w p (x j) = q) :
    (N : ℝ≥0∞) * areaMeasure w V ≤ ENNReal.ofReal (negativeModelDiskArea K R) := by
  classical
  let E := exponential w p
  let m := pointWeight w p
  let P (x : ℂ) := ENNReal.ofReal (negativeModelTangentDensity K m x)
  obtain ⟨D, i, hD, hDisj, hMeas, hSheet⟩ :=
    exists_original_exponential_area_sheets w hw hComplete hK hR hThreshold hCurv p
  have hArea (n : ℕ) : areaMeasure w (E '' D n) ≤ ∫⁻ x in D n, P x := by
    obtain ⟨hImg, hChart, hInj⟩ := hSheet n
    let F := (A.chart (i n)) ∘ E
    have hEnds (x : ℂ) (hx : x ∈ D n) : E x ∈ (A.chart (i n)).source :=
      hChart ⟨x, hx, rfl⟩
    have hDiff (x : ℂ) (hx : x ∈ D n) : DifferentiableAt ℝ F x :=
      (original_exponential_smooth_in_chart w hw p x (i n) (hEnds x hx)).2.differentiableAt
        (by simp)
    have hCov := original_setLIntegral_exp_in_one_chart w (i n) (hMeas n)
      hImg hChart hInj hDiff (fun _ => 1)
    change (∫⁻ _ in E '' D n, (1 : ℝ≥0∞) ∂areaMeasure w) =
      ∫⁻ x in D n, ENNReal.ofReal (w.weight (i n) (F x) * |(fderiv ℝ F x).det|) * 1 at hCov
    simp only [lintegral_const, Measure.restrict_apply_univ, one_mul, mul_one] at hCov
    rw [hCov]
    apply setLIntegral_mono_ae' (hMeas n)
    have hNZ : ∀ᵐ x : ℂ ∂volume, x ≠ 0 := by simp [ae_iff]
    filter_upwards [hNZ] with x hx hxD
    have hxRadius : Real.sqrt m * ‖x‖ < R := (mem_tangentBall_iff_physical_norm w p R x).mp
      (hD ▸ mem_iUnion.mpr ⟨n, hxD⟩)
    have hxThreshold : Real.sqrt K * (Real.sqrt m * ‖x‖) < Real.pi :=
      (mul_lt_mul_of_pos_left hxRadius (Real.sqrt_pos.mpr hK)).trans hThreshold
    obtain ⟨hPos, _, hUpper⟩ :=
      original_exponential_sharp_weighted_det w hw hComplete hK hCurv p (i n) hx
        (hEnds x hxD) hxThreshold
    have hwNonneg : 0 ≤ w.weight (i n) (F x) :=
      (w.positive (i n) _ ((A.chart (i n)).map_source (hEnds x hxD))).le
    change 0 < w.weight (i n) (F x) * (fderiv ℝ F x).det at hPos
    apply ENNReal.ofReal_le_ofReal
    rw [← abs_of_nonneg hwNonneg, ← abs_mul, abs_of_pos hPos]
    simpa only [P, negativeModelTangentDensity, div_div_eq_mul_div, div_div, mul_assoc] using hUpper
  have hB : (tangentBall w p R : Set ℂ) = ball (0 : ℂ) (R / Real.sqrt m) := rfl
  calc
    (N : ℝ≥0∞) * areaMeasure w V ≤ ∑' n, areaMeasure w (E '' D n) :=
      area_mul_le_tsum_area_of_injective_sheets (areaMeasure w) (fun n => (hSheet n).2.2)
        (fun n => (hSheet n).1) hV N (fun q hq => by
          obtain ⟨x, hx, hν, hE⟩ := hPre q hq
          exact ⟨x, hx, fun j => hD.symm ▸ hν j, hE⟩)
    _ ≤ ∑' n, ∫⁻ x in D n, P x := ENNReal.tsum_le_tsum hArea
    _ = ∫⁻ x in (tangentBall w p R : Set ℂ), P x := by rw [← hD, lintegral_iUnion hMeas hDisj]
    _ = ENNReal.ofReal (negativeModelDiskArea K R) := by
      rw [hB]
      exact lintegral_negativeModelTangentDensity hK (pointWeight_pos w p) hR

end WP.V5.Geometry.ConformalNormal.VolumeInjectivity
