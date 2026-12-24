import Papers.WP.Proof.Spectral.CompactPositiveMinmax.FormGreen
import Mathlib.Topology.Order.Compact

noncomputable section
set_option autoImplicit false
open Filter MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace Laplacian Manifold Topology

namespace WP.V5.Spectral.NormalWeakH1
open WP.V5.Geometry.ConformalNormal WP.V5.MeasuredGeometry WP.V5.Spectral.NetLowCount

variable (X : ProperPointedMeasured) [CompactSpace X] (G : ConformalRealization X)

/-- An original surface L² vector is ordinary Euclidean L² on each compact
part of any original chart. This uses the original area and positive density. -/
theorem normal_form_mass_chart_memLp (i : ℕ) (f : SurfaceL2 X) {K : Set ℂ}
    (hK : IsCompact K) (hKT : letI := G.charts; K ⊆ (G.atlas.chart i).target) :
    letI := G.charts
    MemLp (fun z => f ((G.atlas.chart i).symm z)) 2 (volume.restrict K) := by
  let _ := G.charts
  let _ := G.analytic
  let e := G.atlas.chart i
  let w := G.weight.weight i
  let μ := coordinateArea G.weight i
  let ν := (volume.restrict K).withDensity (fun z => ENNReal.ofReal (w z))
  have hK' := hK.isClosed.measurableSet
  have hMeas : AEMeasurable e.symm (μ.restrict e.target) :=
    e.continuousOn_symm.aemeasurable e.open_target.measurableSet
  have hChart : MemLp (fun z => f (e.symm z)) 2 (μ.restrict e.target) := by
    apply MemLp.comp_of_map _ hMeas
    have hMap : (μ.restrict e.target).map e.symm = (areaMeasure G.weight).restrict e.source :=
      normal_area_chart_map G.atlas G.weight i
    rw [hMap, ← G.area_eq]
    exact (Lp.memLp f).mono_measure Measure.restrict_le_self
  have hLocal : MemLp (fun z => f (e.symm z)) 2 ν := by
    change MemLp (fun z ↦ f (e.symm z)) 2 ((volume.restrict K).withDensity (fun z ↦ ENNReal.ofReal (w z)))
    rw [← restrict_withDensity hK']
    exact hChart.mono_measure (Measure.restrict_mono hKT le_rfl)
  obtain ⟨a, ha, hLower⟩ := hK.exists_forall_le' (G.weight.continuous i |>.mono hKT)
    (fun z hz => G.weight.positive i z (hKT hz))
  have hDom : volume.restrict K ≤ ENNReal.ofReal a⁻¹ • ν := by
    change volume.restrict K ≤ ENNReal.ofReal a⁻¹ •
      (volume.restrict K).withDensity (fun z ↦ ENNReal.ofReal (w z))
    rw [← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
    conv_lhs => rw [← withDensity_one (μ := volume.restrict K)]
    apply withDensity_mono
    filter_upwards [ae_restrict_mem hK'] with z hz
    change 1 ≤ ENNReal.ofReal a⁻¹ * ENNReal.ofReal (w z)
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr ha.le), ← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    exact (one_le_inv_mul₀ ha).mpr (hLower z hz)
  exact hLocal.of_measure_le_smul ENNReal.ofReal_ne_top hDom

theorem euclideanLaplacian_local_eq {f g : ℂ → ℝ} {z : ℂ} (h : f =ᶠ[𝓝 z] g) :
    euclideanLaplacian f z = euclideanLaplacian g z := by
  unfold euclideanLaplacian
  congr 1 <;> apply congrArg (fun L : ℂ →L[ℝ] ℝ => L _) <;>
    apply Filter.EventuallyEq.fderiv_eq <;>
    exact h.fderiv.fun_comp (fun L : ℂ →L[ℝ] ℝ => L _)

private theorem normal_laplacian_zero_off_tsupport {u : X → ℝ} {p : X} (hp : p ∉ tsupport u) :
    positiveLaplacianValue X G u p = 0 := by
  let _ := G.charts
  let i := chartIndex G.atlas p
  let e := G.atlas.chart i
  let z := e p
  have hP : p ∈ e.source := chartIndex_mem G.atlas p
  have hz : z ∈ e.target := e.map_source hP
  have hInv : e.symm z ∉ tsupport u := by simpa only [z, e.left_inv hP] using hp
  have hC := (e.continuousOn_symm _ hz).continuousAt (e.open_target.mem_nhds hz)
  have hZero : (fun w => u (e.symm w)) =ᶠ[𝓝 z] (0 : ℂ → ℝ) := by
    filter_upwards [hC.preimage_mem_nhds ((isClosed_tsupport u).isOpen_compl.mem_nhds hInv)] with w hw
    exact image_eq_zero_of_notMem_tsupport hw
  change -euclideanLaplacian (fun w => u (e.symm w)) z / pointWeight G.weight p = 0
  rw [euclideanLaplacian_local_eq hZero]
  simp [euclideanLaplacian, fderiv_zero]

/-- The completed original form gives the precise local distribution
identity for an eigenvector, on the actual original chart and density. -/
theorem normal_compact_form_eigen_chart (u : compactNormalFormSpace X G) (a : ℝ)
    (hMode : ∀ v : compactNormalFormSpace X G,
      ⟪u, v⟫_ℝ = (a + 1) * ⟪compactNormalMass X G u, compactNormalMass X G v⟫_ℝ)
    (i : ℕ) (φ : ℂ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφT : letI := G.charts; tsupport φ ⊆ (G.atlas.chart i).target) :
    letI := G.charts
    let e := G.atlas.chart i
    let f (z : ℂ) := compactNormalMass X G u (e.symm z)
    (∫ z, f z * euclideanLaplacian φ z) = ∫ z, f z * (-a * G.weight.weight i z) * φ z := by
  let _ := G.charts
  let _ := G.analytic
  let _ : IsManifold 𝓘(ℝ, ℂ) ∞ X := isManifold_real_of_complex_analytic
  intro e f
  let v := compactNormalMass X G u
  let w := G.weight.weight i
  let ψ := extendRealFromChart e φ
  have hψD := contMDiff_extension_from_actual_chart (G.atlas.mem_atlas i) hφ hφc hφT
  have hψ := smooth_real_function_of_contMDiff X G hψD
  have hψS := tsupport_extendRealFromChart_subset e hφc hφT
  have hψEq (z : ℂ) (hz : z ∈ e.target) : ψ (e.symm z) = φ z := by
    simp [ψ, extendRealFromChart, e.map_target hz, e.right_inv hz]
  have hφZero (z : ℂ) (hz : z ∉ e.target) : φ z = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hz (hφT h))
  have hΔZero (z : ℂ) (hz : z ∉ e.target) : euclideanLaplacian φ z = 0 := by
    have hEq : φ =ᶠ[𝓝 z] (0 : ℂ → ℝ) := by
      filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds (fun h => hz (hφT h))] with y hy
      exact image_eq_zero_of_notMem_tsupport hy
    rw [euclideanLaplacian_local_eq hEq]
    simp [euclideanLaplacian, fderiv_zero]
  have hChMass : (∫ p, v p * ψ p ∂X.measure) = ∫ z, w z * (f z * φ z) := by
    apply normal_integral_eq_chart X G i ((Lp.aestronglyMeasurable v).mul hψ.1.aestronglyMeasurable)
    · intro p hp
      exact hψS (subset_tsupport ψ (Function.mem_support.mpr (fun h ↦ by
        apply hp
        change v p * ψ p = 0
        rw [h, mul_zero])))
    · intro z hz
      by_contra h
      exact hz (by simp [hφZero z h])
    · intro z hz
      change w z * (f z * ψ (e.symm z)) = w z * (f z * φ z)
      rw [hψEq z hz]
  have hChEnergy : (∫ p, v p * positiveLaplacianValue X G ψ p ∂X.measure) =
      ∫ z, f z * -euclideanLaplacian φ z := by
    apply normal_integral_eq_chart X G i ((Lp.aestronglyMeasurable v).mul
      (normal_positiveLaplacian_continuous X G hψ).aestronglyMeasurable)
    · intro p hp
      apply hψS
      by_contra h
      apply hp
      change v p * positiveLaplacianValue X G ψ p = 0
      rw [normal_laplacian_zero_off_tsupport X G h, mul_zero]
    · intro z hz
      by_contra h
      exact hz (by simp [hΔZero z h])
    · intro z hz
      have hEq : (fun q => ψ (e.symm q)) =ᶠ[𝓝 z] φ := by
        filter_upwards [e.open_target.mem_nhds hz] with q hq
        exact hψEq q hq
      change w z * (f z * positiveLaplacianValue X G ψ (e.symm z)) =
        f z * -euclideanLaplacian φ z
      rw [positiveLaplacianValue_in_chart X G hψ i (e.map_target hz), e.right_inv hz,
        euclideanLaplacian_local_eq hEq]
      change w z * (f z * (-euclideanLaplacian φ z / w z)) = _
      have hw : w z ≠ 0 := (G.weight.positive i z hz).ne'
      field_simp [hw]
      <;> ring
  let ψ₀ : compactSmoothFunctions X G := ⟨ψ, hψ⟩
  have hWeak := compact_form_eigen_weak X G u a hMode ψ₀
  change ⟪v, (compactPositiveLaplacian_memLp X G ψ₀).toLp (positiveLaplacianValue X G ψ)⟫_ℝ =
    a * ⟪v, (compact_smooth_memLp X G hψ).toLp ψ⟫_ℝ at hWeak
  rw [← Lp.toLp_coeFn v (Lp.memLp v), inner_toLp_real, inner_toLp_real, hChMass, hChEnergy] at hWeak
  norm_num only [mul_neg, integral_neg] at hWeak
  rw [show (fun z => f z * (-a * w z) * φ z) = (fun z => -a * (w z * (f z * φ z))) by
    funext z; ring, integral_const_mul]
  linarith

end WP.V5.Spectral.NormalWeakH1
