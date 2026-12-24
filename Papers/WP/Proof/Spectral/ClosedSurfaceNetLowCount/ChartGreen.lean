import Papers.WP.Proof.Spectral.ClosedSurfaceNetLowCount.LocalLaplacian
import Math.Analysis.RealEuclideanGreen
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Green identity for a test supported in one original conformal chart. -/

noncomputable section
set_option autoImplicit false
open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal Manifold Topology

namespace WP.V5.Spectral.NormalWeakH1
open WP.Analysis.CompactMinmax WP.V5.Geometry.ConformalNormal WP.V5.MeasuredGeometry
open WP.V5.Spectral.NetLowCount

variable (X : ProperPointedMeasured) (G : ConformalRealization X)

/-- Cancel the given normal area density in one original chart, for a
quantity supported there and its exact corresponding plane integrand. -/
theorem normal_integral_eq_chart (j : ℕ) {u : X → ℝ} {v : ℂ → ℝ}
    (hu : AEStronglyMeasurable u X.measure)
    (huSupp : letI := G.charts; support u ⊆ (G.atlas.chart j).source)
    (hvSupp : letI := G.charts; support v ⊆ (G.atlas.chart j).target)
    (hEq : letI := G.charts; ∀ z ∈ (G.atlas.chart j).target,
      G.weight.weight j z * u ((G.atlas.chart j).symm z) = v z) :
    (∫ p, u p ∂X.measure) = ∫ z, v z := by
  let _ := G.charts
  let _ := G.analytic
  let e := G.atlas.chart j
  let w := G.weight.weight j
  let μ := coordinateArea G.weight j
  have he : AEMeasurable e.symm (μ.restrict e.target) :=
    e.continuousOn_symm.aemeasurable e.open_target.measurableSet
  have hw : AEMeasurable (fun z ↦ ENNReal.ofReal (w z)) (volume.restrict e.target) :=
    (ENNReal.continuous_ofReal.continuousOn.comp (G.weight.continuous j)
      (fun _ _ ↦ mem_univ _)).aemeasurable e.open_target.measurableSet
  calc
    _ = ∫ p in e.source, u p ∂X.measure :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun _ hp ↦ notMem_support.mp (fun h ↦ hp (huSupp h)))).symm
    _ = ∫ z in e.target, u (e.symm z) ∂μ := by
      have hMap : (μ.restrict e.target).map e.symm = X.measure.restrict e.source := by
        rw [G.area_eq]
        exact normal_area_chart_map G.atlas G.weight j
      rw [← hMap]
      exact integral_map he (by rw [hMap]; exact hu.restrict)
    _ = ∫ z in e.target, v z := by
      change (∫ z, u (e.symm z) ∂
        (volume.withDensity (fun z ↦ ENNReal.ofReal (w z))).restrict e.target) = _
      rw [restrict_withDensity e.open_target.measurableSet,
        integral_withDensity_eq_integral_toReal_smul₀ hw
          (ae_of_all _ (fun _ ↦ ENNReal.ofReal_lt_top))]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem e.open_target.measurableSet] with z hz
      rw [ENNReal.toReal_ofReal (G.weight.positive j z hz).le, smul_eq_mul]
      exact hEq z hz
    _ = _ := setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun _ hz ↦ notMem_support.mp (fun h ↦ hz (hvSupp h)))

theorem restrict_actual_smooth_chart [CompactSpace X] (j : ℕ) {u : X → ℝ}
    (hu : IsSmoothRealFunction X G u)
    (hSup : letI := G.charts; tsupport u ⊆ (G.atlas.chart j).source) :
    letI := G.charts
    let F := restrictRealToChart (G.atlas.chart j) u
    ContDiff ℝ ∞ F ∧ HasCompactSupport F ∧
      tsupport F ⊆ (G.atlas.chart j).target := by
  let _ := G.charts
  classical
  intro F
  let e := G.atlas.chart j
  let K := e '' tsupport u
  have hc : IsCompact (tsupport u) := isClosed_tsupport u |>.isCompact
  have hK : IsCompact K := hc.image_of_continuousOn (e.continuousOn.mono hSup)
  have hKT : K ⊆ e.target := by
    rintro _ ⟨p, hp, rfl⟩
    exact e.map_source (hSup hp)
  have hFK : support F ⊆ K := by
    intro z hz
    change (if z ∈ e.target then u (e.symm z) else 0) ≠ 0 at hz
    by_cases ht : z ∈ e.target
    · refine ⟨e.symm z, subset_tsupport u ?_, e.right_inv ht⟩
      rw [ite_eq_left ht] at hz
      exact hz
    · rw [ite_eq_right ht] at hz
      exact (hz rfl).elim
  have hFS : tsupport F ⊆ K := closure_minimal hFK hK.isClosed
  refine ⟨?_, hK.of_isClosed_subset (isClosed_tsupport F) hFS, hFS.trans hKT⟩
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z ∈ e.target
  · apply ((hu.2 j z hz).contDiffAt (e.open_target.mem_nhds hz)).congr_of_eventuallyEq
    filter_upwards [e.open_target.mem_nhds hz] with w hw
    change (if w ∈ e.target then u (e.symm w) else 0) = u (e.symm w)
    exact ite_eq_left hw
  · have hzK : z ∉ K := fun h ↦ hz (hKT h)
    apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hzK] with w hw
    exact image_eq_zero_of_notMem_tsupport (fun h ↦ hw (hFS h))

theorem gradientPairDensity_zero_outside_tsupport {u g : X → ℝ} {p : X}
    (hp : p ∉ tsupport u) : gradientPairDensity X G u g p = 0 := by
  let _ := G.charts
  let i := chartIndex G.atlas p
  let e := G.atlas.chart i
  have he := e.map_source (chartIndex_mem G.atlas p)
  have hp₀ : e.symm (e p) ∉ tsupport u := by rw [e.left_inv (chartIndex_mem G.atlas p)]; exact hp
  have hc := (e.continuousOn_symm (e p) he).continuousAt (e.open_target.mem_nhds he)
  have hZero : (fun z : ℂ ↦ u (e.symm z)) =ᶠ[𝓝 (e p)] 0 := by
    filter_upwards [hc.tendsto.eventually (isClosed_closure.isOpen_compl.mem_nhds hp₀)] with z hz
    exact image_eq_zero_of_notMem_tsupport hz
  simp only [gradientPairDensity, realChartDerivative, ← show i = chartIndex G.atlas p from rfl,
    ← show e = G.atlas.chart i from rfl, hZero.fderiv_eq, fderiv_zero, Pi.zero_apply, zero_apply,
    zero_mul, zero_add, zero_div]

/-- Green's identity for a test supported in one original chart, using
the very same conformal gradient density and measured carrier. -/
theorem normal_chart_green [CompactSpace X] {u g : X → ℝ}
    (hu : IsSmoothRealFunction X G u) (hg : IsSmoothRealFunction X G g) (j : ℕ)
    (hSupport : letI := G.charts; tsupport u ⊆ (G.atlas.chart j).source) :
    (∫ p, u p * positiveLaplacianValue X G g p ∂X.measure) =
      ∫ p, gradientPairDensity X G u g p ∂X.measure := by
  classical
  let _ := G.charts
  let e := G.atlas.chart j
  let w := G.weight.weight j
  let F := restrictRealToChart e u
  let H := fun z : ℂ ↦ g (e.symm z)
  obtain ⟨hF, hFc, hFsup⟩ := restrict_actual_smooth_chart X G j hu hSupport
  let A := fun z ↦ F z * -euclideanLaplacian H z
  let B := fun z ↦ fderiv ℝ F z 1 * fderiv ℝ H z 1 +
    fderiv ℝ F z Complex.I * fderiv ℝ H z Complex.I
  have hAS : support A ⊆ e.target := by
    intro z hz
    by_contra hn
    have h0 : F z = 0 := image_eq_zero_of_notMem_tsupport (fun h ↦ hn (hFsup h))
    exact hz (by simp [A, h0])
  have hBS : support B ⊆ e.target := by
    intro z hz
    by_contra hn
    have h0 : F =ᶠ[𝓝 z] 0 := by
      filter_upwards [(isClosed_tsupport F).isOpen_compl.mem_nhds (fun h ↦ hn (hFsup h))] with y hy
      exact image_eq_zero_of_notMem_tsupport hy
    exact hz (by simp [B, h0.fderiv_eq])
  have hLeft : (∫ p, u p * positiveLaplacianValue X G g p ∂X.measure) = ∫ z, A z := by
    refine normal_integral_eq_chart X G j
      (hu.1.mul (normal_positiveLaplacian_continuous X G hg)).aestronglyMeasurable
      (fun p hp ↦ hSupport (subset_tsupport u (fun h ↦ hp (by simp [h])))) hAS ?_
    intro z hz
    rw [positiveLaplacianValue_in_chart X G hg j (e.map_target hz), e.right_inv hz]
    have hW : w z ≠ 0 := (G.weight.positive j z hz).ne'
    have hFz : F z = u (e.symm z) := by
      change (if z ∈ e.target then u (e.symm z) else 0) = u (e.symm z)
      exact ite_eq_left hz
    change w z * (u (e.symm z) * (-euclideanLaplacian H z / w z)) =
      F z * -euclideanLaplacian H z
    rw [hFz]
    field_simp [hW]
  have hRight : (∫ p, gradientPairDensity X G u g p ∂X.measure) = ∫ z, B z := by
    refine normal_integral_eq_chart X G j
      (normal_gradientPair_continuous X G hu hg).aestronglyMeasurable ?_ hBS ?_
    · intro p hp
      apply hSupport
      by_contra huOut
      exact hp (gradientPairDensity_zero_outside_tsupport X G (u := u) (g := g) huOut)
    · intro z hz
      rw [gradientPairDensity_in_chart X G hu hg j (e.map_target hz), e.right_inv hz]
      let U := fun y : ℂ ↦ u (e.symm y)
      have he : F =ᶠ[𝓝 z] U := by
        filter_upwards [e.open_target.mem_nhds hz] with y hy
        change (if y ∈ e.target then u (e.symm y) else 0) = u (e.symm y)
        exact ite_eq_left hy
      change w z * ((fderiv ℝ U z 1 * fderiv ℝ H z 1 +
          fderiv ℝ U z Complex.I * fderiv ℝ H z Complex.I) / w z) = B z
      dsimp only [B]
      rw [he.fderiv_eq]
      have hW : w z ≠ 0 := (G.weight.positive j z hz).ne'
      rw [← mul_div_assoc, mul_div_cancel_left₀ _ hW]
  rw [hLeft, hRight]
  exact euclidean_green_real_local e.open_target hF (hg.2 j) hFc hFsup

end WP.V5.Spectral.NormalWeakH1
