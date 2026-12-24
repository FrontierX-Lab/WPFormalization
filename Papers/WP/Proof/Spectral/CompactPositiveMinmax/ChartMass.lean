import Papers.WP.Proof.Spectral.CompactPositiveMinmax.FormGraph
import Papers.WP.Proof.Spectral.ClosedSurfaceNetLowCount.ChartGreen
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

noncomputable section
set_option autoImplicit false
open Filter MeasureTheory Set
open scoped ContDiff ENNReal Manifold Topology

namespace WP.V5.Spectral.NormalWeakH1
open WP.V5.Geometry.ConformalNormal WP.V5.MeasuredGeometry WP.V5.Spectral.NetLowCount

variable (X : ProperPointedMeasured) [CompactSpace X] (G : ConformalRealization X)

private theorem square_hasCompactSupport {M : Type*} [TopologicalSpace M] {u : M → ℝ}
    (hu : HasCompactSupport u) : HasCompactSupport (fun x => (u x) ^ 2) :=
  hu.mono' fun x hx ↦ subset_tsupport u (fun h ↦ hx (by simp [h]))

private theorem real_covector_sq_bound (L : ℂ →L[ℝ] ℝ) :
    ‖L‖ ^ 2 ≤ 2 * (L 1 ^ 2 + L Complex.I ^ 2) := by
  have hnorm : ‖L‖ ≤ |L 1| + |L Complex.I| := by
    apply L.opNorm_le_bound (add_nonneg (abs_nonneg _) (abs_nonneg _))
    intro z
    have hz : z = z.re • (1 : ℂ) + z.im • Complex.I := by
      apply Complex.ext <;> simp
    calc
      ‖L z‖ = |z.re * L 1 + z.im * L Complex.I| := by
        have hL : L z = z.re * L 1 + z.im * L Complex.I := by
          calc
            L z = L (z.re • (1 : ℂ) + z.im • Complex.I) := congrArg L hz
            _ = _ := by rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        rw [hL, Real.norm_eq_abs]
      _ ≤ |z.re| * |L 1| + |z.im| * |L Complex.I| := by
        rw [← abs_mul, ← abs_mul]
        exact abs_add_le _ _
      _ ≤ (|L 1| + |L Complex.I|) * ‖z‖ := by
        rw [add_mul, mul_comm |L 1|, mul_comm |L Complex.I|]
        exact add_le_add (mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm z) (abs_nonneg _))
          (mul_le_mul_of_nonneg_right (Complex.abs_im_le_norm z) (abs_nonneg _))
  calc
    _ ≤ (|L 1| + |L Complex.I|) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    _ ≤ _ := by nlinarith [sq_nonneg (|L 1| - |L Complex.I|), sq_abs (L 1), sq_abs (L Complex.I)]

/-- Chart restriction carries support to the same compact subset
where the original unchanged function is supported. -/
theorem tsupport_restrictRealToChart_subset_image (i : ℕ) {u : X → ℝ}
    (hSup : letI := G.charts; tsupport u ⊆ (G.atlas.chart i).source) :
    letI := G.charts
    tsupport (restrictRealToChart (G.atlas.chart i) u) ⊆ (G.atlas.chart i) '' tsupport u := by
  let _ := G.charts
  classical
  let e := G.atlas.chart i
  have hK := (isClosed_tsupport u).isCompact.image_of_continuousOn (e.continuousOn.mono hSup)
  apply closure_minimal _ hK.isClosed
  intro z hz
  change (if z ∈ e.target then u (e.symm z) else 0) ≠ 0 at hz
  by_cases ht : z ∈ e.target
  · have hu : u (e.symm z) ≠ 0 := by simpa only [ite_eq_left ht] using hz
    exact ⟨e.symm z, subset_tsupport u (Function.mem_support.mpr hu), e.right_inv ht⟩
  · exact (hz (ite_eq_right ht)).elim

/-- The mass of an original localized smooth function is exactly its weighted
chart mass. Its unweighted first derivative has the same conformal energy,
up to the fixed comparison of real covectors with their two coordinates. -/
theorem actual_chart_mass_and_gradient (i : ℕ) {u : X → ℝ}
    (hu : IsSmoothRealFunction X G u) (hSup : letI := G.charts; tsupport u ⊆ (G.atlas.chart i).source) :
    letI := G.charts
    let F := restrictRealToChart (G.atlas.chart i) u
    (∫ p, (u p) ^ 2 ∂X.measure) = ∫ z, G.weight.weight i z * (F z) ^ 2 ∧
    (∫ z, ‖fderiv ℝ F z‖ ^ 2) ≤ 2 * ∫ p, gradientPairDensity X G u u p ∂X.measure := by
  let _ := G.charts
  classical
  intro F
  let e := G.atlas.chart i
  let w := G.weight.weight i
  obtain ⟨hF, hFc, hFt⟩ := restrict_actual_smooth_chart X G i hu hSup
  have hFzero {z : ℂ} (hz : z ∉ e.target) : F z = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hz (hFt h))
  have hFDerivZero {z : ℂ} (hz : z ∉ e.target) : fderiv ℝ F z = 0 := by
    have he : F =ᶠ[𝓝 z] 0 := by
      filter_upwards [(isClosed_tsupport F).isOpen_compl.mem_nhds (fun h => hz (hFt h))] with y hy
      exact image_eq_zero_of_notMem_tsupport hy
    rw [he.fderiv_eq, fderiv_zero]
    rfl
  refine ⟨?_, ?_⟩
  · apply normal_integral_eq_chart X G i (hu.1.pow 2).aestronglyMeasurable
    · exact fun p hp => hSup (subset_tsupport u (fun h => hp (by simp [h])))
    · exact fun z hz => by by_contra h; exact hz (by simp [hFzero h])
    · intro z hz
      simp [F, e, w, restrictRealToChart, hz]
  · let B (z : ℂ) := (fderiv ℝ F z 1) ^ 2 + (fderiv ℝ F z Complex.I) ^ 2
    have hB : (∫ p, gradientPairDensity X G u u p ∂X.measure) = ∫ z, B z := by
      apply normal_integral_eq_chart X G i (normal_gradientPair_continuous X G hu hu).aestronglyMeasurable
      · intro p hp
        apply hSup
        by_contra h
        exact hp (gradientPairDensity_zero_outside_tsupport X G h)
      · intro z hz
        by_contra h
        exact hz (by simp [B, hFDerivZero h])
      · intro z hz
        have he : F =ᶠ[𝓝 z] (fun q : ℂ => u (e.symm q)) := by
          filter_upwards [e.open_target.mem_nhds hz] with q hq
          simp [F, e, restrictRealToChart, hq]
        rw [gradientPairDensity_in_chart X G hu hu i (e.map_target hz), e.right_inv hz]
        simp only [B, he.fderiv_eq, realChartDerivative, sq]
        field_simp [(G.weight.positive i z hz).ne']
        rfl
    have hD : Continuous (fderiv ℝ F) := hF.continuous_fderiv (by simp)
    have hDc : HasCompactSupport (fderiv ℝ F) := hFc.fderiv ℝ
    have hIntD : Integrable (fun z => ‖fderiv ℝ F z‖ ^ 2) :=
      (hD.norm.pow 2).integrable_of_hasCompactSupport (square_hasCompactSupport hDc.norm)
    have hInt (v : ℂ) : Integrable (fun z => (fderiv ℝ F z v) ^ 2) :=
      ((hD.clm_apply continuous_const).pow 2).integrable_of_hasCompactSupport
        (square_hasCompactSupport (hFc.fderiv_apply ℝ v))
    rw [hB, ← integral_const_mul]
    exact integral_mono hIntD ((hInt 1).add (hInt Complex.I) |>.const_mul 2)
      (fun z => real_covector_sq_bound (fderiv ℝ F z))

/-- The Euclidean chart coefficient uses the original complex chart followed
by the linear isometry given by its real orthonormal basis. -/
def realEuclideanChartMass (i : ℕ) (u : X → ℝ) : EuclideanSpace ℝ (Fin 2) → ℝ :=
  letI := G.charts
  restrictRealToChart (G.atlas.chart i) u ∘ Complex.orthonormalBasisOneI.repr.symm

private theorem euclidean_chart_measure_preserving :
    MeasurePreserving (Complex.orthonormalBasisOneI.repr.symm : EuclideanSpace ℝ (Fin 2) → ℂ) :=
  Complex.orthonormalBasisOneI.repr.symm.measurePreserving

/-- The Euclidean re-expression retains the same derivative bound and exact
unweighted L² norm. -/
theorem real_euclidean_chart_mass_and_gradient (i : ℕ) {u : X → ℝ}
    (hu : IsSmoothRealFunction X G u) (hSup : letI := G.charts; tsupport u ⊆ (G.atlas.chart i).source) :
    letI := G.charts
    let F := restrictRealToChart (G.atlas.chart i) u
    let f := realEuclideanChartMass X G i u
    ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
    (∫ q, (f q) ^ 2) = (∫ z, (F z) ^ 2) ∧
    (∫ q, ‖fderiv ℝ f q‖ ^ 2) ≤ 2 * ∫ p, gradientPairDensity X G u u p ∂X.measure := by
  let _ := G.charts
  intro F f
  let T := Complex.orthonormalBasisOneI.repr.symm
  let L := T.toContinuousLinearEquiv
  obtain ⟨hF, hFc, _⟩ := restrict_actual_smooth_chart X G i hu hSup
  have hF' := hF.differentiable (by simp)
  refine ⟨hF.comp L.contDiff, hFc.comp_homeomorph L.toHomeomorph, ?_, ?_⟩
  · exact euclidean_chart_measure_preserving.integral_comp
      T.toHomeomorph.toMeasurableEquiv.measurableEmbedding (fun z : ℂ ↦ (F z) ^ 2)
  · have hBound : (∫ q, ‖fderiv ℝ f q‖ ^ 2) ≤ ∫ q, ‖fderiv ℝ F (T q)‖ ^ 2 := by
      apply integral_mono
      · have hfd : Continuous (fderiv ℝ f) := (hF.comp L.contDiff).continuous_fderiv (by simp)
        have hfc : HasCompactSupport f := hFc.comp_homeomorph L.toHomeomorph
        exact (hfd.norm.pow 2).integrable_of_hasCompactSupport
          (square_hasCompactSupport (hfc.fderiv ℝ).norm)
      · have hFd : Continuous (fderiv ℝ F ∘ L) :=
          (hF.continuous_fderiv (by simp)).comp L.continuous
        exact (hFd.norm.pow 2).integrable_of_hasCompactSupport
          (square_hasCompactSupport ((hFc.fderiv ℝ).comp_homeomorph L.toHomeomorph).norm)
      · intro q
        change ‖fderiv ℝ (F ∘ L) q‖ ^ 2 ≤ _
        rw [fderiv_comp q (hF' _) L.differentiableAt, L.fderiv]
        apply pow_le_pow_left₀ (norm_nonneg _)
        exact ((fderiv ℝ F (T q)).opNorm_comp_le _).trans
          (mul_le_of_le_one_right (norm_nonneg _) T.toLinearIsometry.norm_toContinuousLinearMap_le)
    refine hBound.trans ?_
    rw [euclidean_chart_measure_preserving.integral_comp T.toHomeomorph.toMeasurableEquiv.measurableEmbedding
      (fun z => ‖fderiv ℝ F z‖ ^ 2)]
    exact (actual_chart_mass_and_gradient X G i hu hSup).2

/-- Compare the fixed weighted surface L² mass to an unweighted chart L²
mass on a fixed compact subset of the original chart target. -/
theorem real_euclidean_chart_mass_compare (i : ℕ) {u : X → ℝ}
    (hu : IsSmoothRealFunction X G u) (hSup : letI := G.charts; tsupport u ⊆ (G.atlas.chart i).source)
    {K : Set ℂ} (hK : letI := G.charts; (G.atlas.chart i) '' tsupport u ⊆ K)
    {a b : ℝ} (ha : letI := G.charts; ∀ z ∈ K, a ≤ G.weight.weight i z)
    (hb : letI := G.charts; ∀ z ∈ K, G.weight.weight i z ≤ b) :
    let f := realEuclideanChartMass X G i u
    a * (∫ q, (f q) ^ 2) ≤ (∫ p, (u p) ^ 2 ∂X.measure) ∧
    (∫ p, (u p) ^ 2 ∂X.measure) ≤ b * (∫ q, (f q) ^ 2) := by
  let _ := G.charts
  intro f
  let e := G.atlas.chart i
  let F := restrictRealToChart e u
  let w := G.weight.weight i
  obtain ⟨hF, hFc, hFT⟩ := restrict_actual_smooth_chart X G i hu hSup
  have hFS := tsupport_restrictRealToChart_subset_image X G i hSup
  have hIntF : Integrable (fun z => (F z) ^ 2) :=
    (hF.continuous.pow 2).integrable_of_hasCompactSupport (square_hasCompactSupport hFc)
  have hWOn : ContinuousOn (fun z ↦ w z * (F z) ^ 2) e.target :=
    (G.weight.continuous i).mul (hF.continuous.pow 2).continuousOn
  have hF2T : tsupport (fun z ↦ (F z) ^ 2) ⊆ e.target := by
    apply closure_minimal _ (isClosed_tsupport F)
      |>.trans hFT
    intro z hz
    exact subset_tsupport F (fun h ↦ hz (by simp [h]))
  have hWContinuous := hWOn.continuous_of_tsupport_subset e.open_target
    (tsupport_mul_subset_right.trans hF2T)
  have hIntW : Integrable (fun z => w z * (F z) ^ 2) :=
    hWContinuous.integrable_of_hasCompactSupport (square_hasCompactSupport hFc).mul_left
  have hEq := (actual_chart_mass_and_gradient X G i hu hSup).1
  have hEu := (real_euclidean_chart_mass_and_gradient X G i hu hSup).2.2.1
  rw [hEq, hEu, ← integral_const_mul, ← integral_const_mul]
  constructor
  · apply integral_mono (hIntF.const_mul _) hIntW
    intro z
    by_cases hz : z ∈ K
    · exact mul_le_mul_of_nonneg_right (ha z hz) (sq_nonneg _)
    · have hzF : F z = 0 := image_eq_zero_of_notMem_tsupport (fun h => hz (hK (hFS h)))
      simp [hzF]
  · apply integral_mono hIntW (hIntF.const_mul _)
    intro z
    by_cases hz : z ∈ K
    · exact mul_le_mul_of_nonneg_right (hb z hz) (sq_nonneg _)
    · have hzF : F z = 0 := image_eq_zero_of_notMem_tsupport (fun h => hz (hK (hFS h)))
      simp [hzF]

/-- The compact localization error is controlled by the actual mass and
conformal gradient of the whole function, using the product rule in its own
selected chart. -/
theorem gradientPairDensity_product_le {ρ u : X → ℝ}
    (hρ : IsSmoothRealFunction X G ρ) (hu : IsSmoothRealFunction X G u) (p : X) :
    gradientPairDensity X G (ρ * u) (ρ * u) p ≤
      2 * ((ρ p) ^ 2 * gradientPairDensity X G u u p +
        (u p) ^ 2 * gradientPairDensity X G ρ ρ p) := by
  let _ := G.charts
  let i := chartIndex G.atlas p
  let e := G.atlas.chart i
  let z := e p
  let w := pointWeight G.weight p
  have hp : p ∈ e.source := chartIndex_mem G.atlas p
  have hz : z ∈ e.target := e.map_source hp
  have hD (f : X → ℝ) (hf : IsSmoothRealFunction X G f) :
      DifferentiableAt ℝ (fun y => f (e.symm y)) z :=
    ((hf.2 i z hz).contDiffAt (e.open_target.mem_nhds hz)).differentiableAt (by simp)
  have hProd (v : ℂ) : realChartDerivative X G (ρ * u) i z v =
      ρ p * realChartDerivative X G u i z v + u p * realChartDerivative X G ρ i z v := by
    unfold realChartDerivative
    rw [show (fun x : ℂ => (ρ * u) (e.symm x)) =
      (fun x => ρ (e.symm x)) * (fun x => u (e.symm x)) from rfl, fderiv_mul (hD ρ hρ) (hD u hu)]
    simp [z, e.left_inv hp]
    rfl
  unfold gradientPairDensity
  change (realChartDerivative X G (ρ * u) i z 1 * realChartDerivative X G (ρ * u) i z 1 +
    realChartDerivative X G (ρ * u) i z Complex.I * realChartDerivative X G (ρ * u) i z Complex.I) / w ≤ _
  rw [hProd, hProd]
  change _ ≤ 2 * ((ρ p) ^ 2 * ((_ * _ + _ * _) / w) + (u p) ^ 2 * ((_ * _ + _ * _) / w))
  have hw : 0 < w := pointWeight_pos G.weight p
  generalize realChartDerivative X G u i z 1 = ux
  generalize realChartDerivative X G u i z Complex.I = uy
  generalize realChartDerivative X G ρ i z 1 = rx
  generalize realChartDerivative X G ρ i z Complex.I = ry
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ hw.le
  nlinarith [sq_nonneg (ρ p * ux - u p * rx), sq_nonneg (ρ p * uy - u p * ry)]

end WP.V5.Spectral.NormalWeakH1
