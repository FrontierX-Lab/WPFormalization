import Papers.WP.Proof.Geometry.ConformalMetricConstruction.OriginalExponentialSmooth
import Papers.WP.Proof.Geometry.ConformalMetricConstruction.NormalCoordinates.NormalExponentialComparison
import Papers.WP.Proof.Geometry.NormalVolumeInjectivity.SharpJacobiComparison
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Topology.IsLocalHomeomorph

/-! Sharp area distortion and nonsingularity of the actual exponential from
curvature bounds on the original closed surface. -/

noncomputable section
set_option autoImplicit false
open Complex Function Set
open scoped ContDiff Manifold

namespace WP.V5.Geometry.ConformalNormal.MetricConstruction

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [T2Space M] [CompactSpace M]
  [IsManifold 𝓘(ℂ, ℂ) ω M] {A : CountableAtlas M} (w : AtlasWeight M A)

/-- Every positive velocity radius has smoothness for the actual original
exponential on a compact conformal surface. -/
theorem original_smoothExponentialRadius (hw : SmoothWeight M w) (p : M)
    {r : ℝ} (hr : 0 < r) : IsSmoothExponentialRadius w p r :=
  ⟨hr, (continuous_original_exponential w hw p).continuousOn,
    fun i v _ hi => (original_exponential_smooth_in_chart w hw p v i hi).2⟩

/-- A nonzero velocity shorter than the comparison conjugacy threshold has
positive Jacobian. The sharp upper bound is the same hyperbolic polar
Jacobian divided by physical radius, in the original area density. -/
theorem original_exponential_sharp_weighted_det (hw : SmoothWeight M w)
    (hComplete : GeodesicallyComplete w) {K : ℝ} (hK : 0 < K)
    (hCurv : ∀ p, |gaussianCurvature w p| ≤ K) (p : M) (i : ℕ) {x : ℂ}
    (hx : x ≠ 0) (hi : exponential w p x ∈ (A.chart i).source)
    (hShort : Real.sqrt K * (Real.sqrt (pointWeight w p) * ‖x‖) < Real.pi) :
    let t := Real.sqrt (pointWeight w p) * ‖x‖
    let F := (A.chart i) ∘ exponential w p
    let D := w.weight i (F x) * (fderiv ℝ F x).det
    0 < D ∧
      pointWeight w p * (Real.sin (Real.sqrt K * t) / Real.sqrt K / t) ≤ D ∧
      D ≤ pointWeight w p * (Real.sinh (Real.sqrt K * t) / Real.sqrt K / t) := by
  intro t F D
  let m := pointWeight w p
  let v := t⁻¹ • x
  let r := t + 1
  let b := originalNormalAngularCoefficient w p v
  let κ (a : ℝ) := gaussianCurvature w (exponential w p (a • v))
  have hm : 0 < m := pointWeight_pos w p
  have ht : 0 < t := mul_pos (Real.sqrt_pos.mpr hm) (norm_pos_iff.mpr hx)
  have hEq : t • v = x := by simp only [v, smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
  have hS : t ^ 2 = m * ‖x‖ ^ 2 := by
    rw [show t = Real.sqrt m * ‖x‖ from rfl, mul_pow, Real.sq_sqrt hm.le]
  have hUnit : m * ‖v‖ ^ 2 = 1 := by
    rw [show v = t⁻¹ • x from rfl, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr ht.le), mul_pow, mul_left_comm, ← hS,
      ← mul_pow, inv_mul_cancel₀ ht.ne', one_pow]
  have hNorm : Real.sqrt m * ‖v‖ = 1 := by
    apply (sq_eq_sq₀ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) zero_le_one).mp
    simpa only [mul_pow, Real.sq_sqrt hm.le, one_pow] using hUnit
  have hr : 0 < r := by dsimp [r]; linarith
  have hRadius := original_smoothExponentialRadius w hw p hr
  have hInside (a : ℝ) (ha : a ∈ Icc 0 t) :
      a • v ∈ (tangentBall w p r : Set ℂ) := by
    rw [mem_tangentBall_iff_physical_norm, norm_smul, Real.norm_eq_abs, abs_of_nonneg ha.1]
    change Real.sqrt m * (a * ‖v‖) < r
    calc
      Real.sqrt m * (a * ‖v‖) = a := by rw [mul_left_comm, hNorm, mul_one]
      _ < r := by dsimp [r]; linarith [ha.2]
  have hB (a : ℝ) (ha : a ∈ Icc 0 t) :
      HasDerivAt b (deriv b a) a ∧ HasDerivAt (deriv b) (-κ a * b a) a :=
    hasDerivAt_original_normal_angular_jacobi w hComplete hw hRadius (hInside a ha) hUnit
  obtain ⟨hZero, hOne⟩ := original_normal_angular_jacobi_initial w hComplete hw hRadius hUnit
  have hComparison := VolumeInjectivity.scalar_jacobi_sharp_comparison ht hK hShort
    (fun a ha => (hB a ha).1) (fun a ha => (hB a ha).2) hZero hOne.deriv
    (fun a _ => hCurv _) ⟨ht, le_rfl⟩
  have hVi : v ≠ 0 := by intro h; simp [h] at hUnit
  obtain ⟨V, hV, hJ, hE⟩ := exists_original_exponential_radial_angular_frame w hComplete hw
    hRadius i hUnit ht (hInside t ⟨ht.le, le_rfl⟩) (hEq ▸ hi)
  have hDet : D = m * (b t / t) := by
    change w.weight i (F x) * LinearMap.det (fderiv ℝ F x).toLinearMap = _
    rw [← hEq]
    exact weighted_normalFrame_det hVi hV hJ hE
  rw [hDet]
  exact ⟨mul_pos hm (div_pos hComparison.1 ht),
    mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hComparison.2.1 ht.le) hm.le,
    mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hComparison.2.2 ht.le) hm.le⟩


/-- In the chosen original chart at any endpoint below the conjugacy
threshold, the derivative of the original exponential is invertible. -/
theorem exists_original_exponential_derivative_equiv (hw : SmoothWeight M w)
    (hComplete : GeodesicallyComplete w) {K : ℝ} (hK : 0 < K)
    (hCurv : ∀ p, |gaussianCurvature w p| ≤ K) (p : M) (x : ℂ)
    (hShort : Real.sqrt K * (Real.sqrt (pointWeight w p) * ‖x‖) < Real.pi) :
    let i := chartIndex A (exponential w p x)
    ∃ L : ℂ ≃L[ℝ] ℂ,
      HasFDerivAt ((A.chart i) ∘ exponential w p) (L : ℂ →L[ℝ] ℂ) x := by
  intro i
  let F := (A.chart i) ∘ exponential w p
  let D := fderiv ℝ F x
  have hi : exponential w p x ∈ (A.chart i).source := chartIndex_mem A _
  have hDif : DifferentiableAt ℝ F x :=
    (original_exponential_smooth_in_chart w hw p x i hi).2.differentiableAt (by simp)
  have hD : D.det ≠ 0 := by
    by_cases hx : x = 0
    · subst x
      have hi₀ : i = chartIndex A p := congrArg (chartIndex A) (original_exponential_zero w hComplete p)
      have hRadius := original_smoothExponentialRadius w hw p (r := 1) zero_lt_one
      have hId := fderiv_original_exponential_zero_of_smooth_radius w hComplete hRadius
      change (fderiv ℝ ((A.chart i) ∘ exponential w p) 0).det ≠ 0
      rw [hi₀, hId]
      simp [ContinuousLinearMap.det]
    · have hPos := (original_exponential_sharp_weighted_det w hw hComplete hK hCurv p i hx hi hShort).1
      intro hZero
      change 0 < w.weight i (F x) * D.det at hPos
      rw [hZero, mul_zero] at hPos
      exact lt_irrefl _ hPos
  have hinj : D.ker = ⊥ := by
    by_contra hKer
    exact hD (LinearMap.det_eq_zero_iff_ker_ne_bot.mpr hKer)
  have hsurj : D.range = ⊤ := LinearMap.range_eq_top.mpr
    (LinearMap.surjective_of_injective (LinearMap.ker_eq_bot.mp hinj))
  let L := ContinuousLinearEquiv.ofBijective D hinj hsurj
  exact ⟨L, hDif.hasFDerivAt⟩

/-- The original exponential is a local homeomorphism throughout the open
velocity region below the sharp comparison threshold. -/
theorem original_exponential_isLocalHomeomorphOn (hw : SmoothWeight M w)
    (hComplete : GeodesicallyComplete w) {K : ℝ} (hK : 0 < K)
    (hCurv : ∀ p, |gaussianCurvature w p| ≤ K) (p : M) :
    IsLocalHomeomorphOn (exponential w p)
      {x | Real.sqrt K * (Real.sqrt (pointWeight w p) * ‖x‖) < Real.pi} := by
  apply (isLocalHomeomorphOn_iff_isOpenEmbedding_restrict (f := exponential w p)
    (s := {x : ℂ | Real.sqrt K * (Real.sqrt (pointWeight w p) * ‖x‖) < Real.pi})).2
  intro x hx
  let E := exponential w p
  let i := chartIndex A (E x)
  let e := A.chart i
  let F := e ∘ E
  have hEnd : E x ∈ e.source := chartIndex_mem A _
  have hSmooth : ContDiffAt ℝ ∞ F x := (original_exponential_smooth_in_chart w hw p x i hEnd).2
  obtain ⟨L, hL⟩ := exists_original_exponential_derivative_equiv w hw hComplete hK hCurv p x hx
  have hN : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  let g := hSmooth.toOpenPartialHomeomorph F hL hN
  let C := g.trans e.symm
  let U := E ⁻¹' e.source
  have hU : IsOpen U := e.open_source.preimage (continuous_original_exponential w hw p)
  let G := C.restrOpen U hU
  have hG : x ∈ G.source := by
    change x ∈ C.source ∩ U
    refine ⟨?_, hEnd⟩
    rw [OpenPartialHomeomorph.trans_source]
    exact ⟨hSmooth.mem_toOpenPartialHomeomorph_source hL hN, e.map_source hEnd⟩
  refine ⟨G.source, G.open_source.mem_nhds hG, ?_⟩
  have hEq : G.source.domRestrict E = G.source.domRestrict G := by
    funext y
    have hY : E y ∈ e.source := (show (y : ℂ) ∈ C.source ∩ U from y.2).2
    exact (e.left_inv hY).symm
  rw [hEq]
  exact G.isOpenEmbedding_restrict

end WP.V5.Geometry.ConformalNormal.MetricConstruction
