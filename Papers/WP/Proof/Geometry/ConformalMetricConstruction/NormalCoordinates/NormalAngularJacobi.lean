import Papers.WP.Proof.Geometry.ConformalMetricConstruction.NormalCoordinates.JacobiScalarReduction

/-! The actual angular Jacobi coefficient in the original conformal normal coordinates. -/

noncomputable section
set_option autoImplicit false
open Complex Filter Function Set
open scoped ComplexConjugate ContDiff InnerProductSpace Manifold Topology

namespace WP.V5.Geometry.ConformalNormal.MetricConstruction

private theorem inner_mul_I_self (v : ℂ) : ⟪v, I * v⟫_ℝ = 0 := by
  simp [Complex.inner, Complex.mul_re, Complex.mul_im]
  ring

private theorem left_inner_zero_eq_rotated_smul {v j : ℂ} (hv : v ≠ 0)
    (hj : ⟪v, j⟫_ℝ = 0) :
    j = (((j / (I * v)).re : ℝ) : ℂ) * I * v := by
  let q := j / (I * v)
  have hq : q * (I * v) = j := div_mul_cancel₀ _ (mul_ne_zero I_ne_zero hv)
  have hI : ⟪v, q * (I * v)⟫_ℝ = -q.im * ‖v‖ ^ 2 := by
    simp only [Complex.inner, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      Complex.mul_re, Complex.mul_im, Complex.conj_im, Complex.conj_re,
      Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add, zero_sub]
    ring
  rw [hq, hj] at hI
  have hIm : q.im = 0 := by
    have hN := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)
    have hh := (mul_eq_zero.mp hI.symm).resolve_right hN
    exact neg_eq_zero.mp hh
  have hRe : q = (q.re : ℂ) := Complex.ext rfl (by simpa only [Complex.ofReal_im] using hIm)
  calc
    j = q * (I * v) := hq.symm
    _ = (q.re : ℂ) * (I * v) := congrArg (· * (I * v)) hRe
    _ = (q.re : ℂ) * I * v := (mul_assoc _ _ _).symm

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  {A : CountableAtlas M} (w : AtlasWeight M A)

def normalAngularCoefficientInChart (p : M) (v : ℂ) (i : ℕ) (a : ℝ) : ℝ :=
  let Z := originalNormalVariation w p v (I * v) i
  (variationTransverseDerivative Z (a, 0) / (I * variationTimeDerivative Z (a, 0))).re

variable [IsManifold 𝓘(ℂ, ℂ) ω M]

private theorem original_chart_angular_unit_speed (hComplete : GeodesicallyComplete w)
    (hw : SmoothWeight M w) {p : M} {r : ℝ} (h : IsSmoothExponentialRadius w p r)
    (i : ℕ) {v : ℂ} {t : ℝ} (hv : t • v ∈ (tangentBall w p r : Set ℂ))
    (hp : exponential w p (t • v) ∈ (A.chart i).source)
    (hUnit : pointWeight w p * ‖v‖ ^ 2 = 1) :
    let Z := originalNormalVariation w p v (I * v) i
    w.weight i (Z (t, 0)) * ‖variationTimeDerivative Z (t, 0)‖ ^ 2 = 1 := by
  have hSpeed := original_variation_squared_speed w hComplete hw h i (u := I * v) (s := 0)
    (by simpa only [zero_smul, add_zero] using hv)
    (by simpa only [zero_smul, add_zero] using hp)
  simpa only [zero_smul, add_zero, hUnit] using hSpeed

private theorem original_chart_angular_unit_speed_ne (hComplete : GeodesicallyComplete w)
    (hw : SmoothWeight M w) {p : M} {r : ℝ} (h : IsSmoothExponentialRadius w p r)
    (i : ℕ) {v : ℂ} {t : ℝ} (hv : t • v ∈ (tangentBall w p r : Set ℂ))
    (hp : exponential w p (t • v) ∈ (A.chart i).source)
    (hUnit : pointWeight w p * ‖v‖ ^ 2 = 1) :
    variationTimeDerivative (originalNormalVariation w p v (I * v) i) (t, 0) ≠ 0 := by
  intro hZero
  have hSpeed := original_chart_angular_unit_speed w hComplete hw h i hv hp hUnit
  dsimp only at hSpeed
  simp [hZero] at hSpeed

/-- In the actual angular variation, the transverse field is the actual
Jacobi coefficient times the rotated geodesic tangent. -/
theorem original_chart_angular_field_eq (hComplete : GeodesicallyComplete w)
    (hw : SmoothWeight M w) {p : M} {r : ℝ} (h : IsSmoothExponentialRadius w p r)
    (i : ℕ) {v : ℂ} {t : ℝ} (hv : t • v ∈ (tangentBall w p r : Set ℂ))
    (hp : exponential w p (t • v) ∈ (A.chart i).source)
    (hUnit : pointWeight w p * ‖v‖ ^ 2 = 1) :
    let Z := originalNormalVariation w p v (I * v) i
    variationTransverseDerivative Z (t, 0) =
      (normalAngularCoefficientInChart w p v i t : ℂ) * I * variationTimeDerivative Z (t, 0) := by
  intro Z
  have hPair := original_variation_gauss_pair w hComplete hw h i (u := I * v) hv hp
  dsimp only at hPair
  rw [inner_mul_I_self, mul_zero, mul_zero, coordinateInner] at hPair
  have hz : Z (t, 0) ∈ (A.chart i).target := by
    simpa only [Z, originalNormalVariation, zero_smul, add_zero] using (A.chart i).map_source hp
  have hm := (w.positive i _ hz).ne'
  exact left_inner_zero_eq_rotated_smul
    (original_chart_angular_unit_speed_ne w hComplete hw h i hv hp hUnit)
    ((mul_eq_zero.mp hPair).resolve_left hm)

/-- The angular coefficient is smooth in the original normal chart. -/
theorem contDiffAt_original_chart_angular_coefficient (hComplete : GeodesicallyComplete w)
    (hw : SmoothWeight M w) {p : M} {r : ℝ} (h : IsSmoothExponentialRadius w p r)
    (i : ℕ) {v : ℂ} {t : ℝ} (hv : t • v ∈ (tangentBall w p r : Set ℂ))
    (hp : exponential w p (t • v) ∈ (A.chart i).source)
    (hUnit : pointWeight w p * ‖v‖ ^ 2 = 1) :
    ContDiffAt ℝ ∞ (normalAngularCoefficientInChart w p v i) t := by
  let Z := originalNormalVariation w p v (I * v) i
  let F : ℝ → ℝ × ℝ := fun a ↦ (a, 0)
  have hF : ContDiffAt ℝ ∞ F t := contDiff_id.contDiffAt.prodMk contDiffAt_const
  have hZ : ContDiffAt ℝ ∞ Z (t, 0) :=
    contDiffAt_original_exponential_variation w h i
      (by simpa only [zero_smul, add_zero] using hv)
      (by simpa only [zero_smul, add_zero] using hp)
  have hV := (contDiffAt_variationTimeDerivative hZ).comp t hF
  have hJ : ContDiffAt ℝ ∞ (fun a ↦ variationTransverseDerivative Z (a, 0)) t :=
    ContDiffAt.comp (f := F) t (contDiffAt_variationTransverseDerivative hZ) hF
  have hd : ContDiffAt ℝ ∞ (fun a ↦ I * variationTimeDerivative Z (a, 0)) t :=
    contDiffAt_const.mul hV
  have hn := mul_ne_zero I_ne_zero
    (original_chart_angular_unit_speed_ne w hComplete hw h i hv hp hUnit)
  have hQ : ContDiffAt ℝ ∞
      (fun a ↦ variationTransverseDerivative Z (a, 0) /
        (I * variationTimeDerivative Z (a, 0))) t :=
    by simpa only [div_eq_mul_inv] using hJ.mul (hd.fun_inv hn)
  exact Complex.reCLM.contDiff.contDiffAt.comp t hQ

set_option maxHeartbeats 900000 in
-- The linearization and scalar reduction are specialized to the same actual variation.
/-- The angular coefficient satisfies the precise Jacobi equation for the
original conformal metric in each original endpoint chart. -/
theorem hasDerivAt_original_chart_angular_jacobi (hComplete : GeodesicallyComplete w)
    (hw : SmoothWeight M w) {p : M} {r : ℝ} (h : IsSmoothExponentialRadius w p r)
    (i : ℕ) {v : ℂ} {t : ℝ} (hv : t • v ∈ (tangentBall w p r : Set ℂ))
    (hp : exponential w p (t • v) ∈ (A.chart i).source)
    (hUnit : pointWeight w p * ‖v‖ ^ 2 = 1) :
    let b := normalAngularCoefficientInChart w p v i
    HasDerivAt (deriv b)
      (-localCurvature w i ((A.chart i) (exponential w p (t • v))) * b t) t := by
  intro b
  let Z := originalNormalVariation w p v (I * v) i
  let z (a : ℝ) := Z (a, 0)
  let V (a : ℝ) := variationTimeDerivative Z (a, 0)
  let J (a : ℝ) := variationTransverseDerivative Z (a, 0)
  let J₁ (a : ℝ) := variationTransverseDerivative (variationTimeDerivative Z) (a, 0)
  let C (q : ℂ) := complexCoefficient (fderiv ℝ (halfLogWeight w i) q)
  have hv' : t • (v + (0 : ℝ) • (I * v)) ∈ (tangentBall w p r : Set ℂ) := by
    simpa only [zero_smul, add_zero] using hv
  have hp' : exponential w p (t • (v + (0 : ℝ) • (I * v))) ∈ (A.chart i).source := by
    simpa only [zero_smul, add_zero] using hp
  have hZ : ContDiffAt ℝ ∞ Z (t, 0) := contDiffAt_original_exponential_variation w h i hv' hp'
  have hzt : z t ∈ (A.chart i).target := (A.chart i).map_source hp'
  have hb : ContDiffAt ℝ ∞ b t :=
    contDiffAt_original_chart_angular_coefficient w hComplete hw h i hv hp hUnit
  have hϕ := contDiffAt_original_halfLogWeight w hw i hzt
  have hVnonzero : V t ≠ 0 := original_chart_angular_unit_speed_ne w hComplete hw h i hv hp hUnit
  have hz : HasDerivAt z (V t) t := hasDerivAt_variationTime (hZ.differentiableAt (by simp))
  have hJ₁ : HasDerivAt J₁ (-(2 * V t * J₁ t * C (z t)) -
      V t ^ 2 * fderiv ℝ C (z t) (J t)) t :=
    hasDerivAt_original_variation_jacobi w hComplete hw h i hv' hp'
  have hNear : ContinuousAt (fun a : ℝ ↦ (a, (0 : ℝ))) t :=
    (continuous_id.prodMk continuous_const).continuousAt
  have hLocal : ∀ᶠ a in 𝓝 t, HasDerivAt V (-(V a ^ 2) * C (z a)) a ∧
      HasDerivAt J (J₁ a) a ∧ J a = (b a : ℂ) * I * V a := by
    filter_upwards [hNear.tendsto.eventually (eventually_original_variation_mem w h i hv' hp')]
      with a ha
    have hAccess : a • (v + (0 : ℝ) • (I * v)) ∈ (tangentBall w p r : Set ℂ) ∧
        exponential w p (a • (v + (0 : ℝ) • (I * v))) ∈ (A.chart i).source := ha
    have hAccess' : a • v ∈ (tangentBall w p r : Set ℂ) ∧
        exponential w p (a • v) ∈ (A.chart i).source := by
      simpa only [zero_smul, add_zero] using hAccess
    have hD : HasDerivAt V (geodesicAcceleration w i (z a) (V a)) a :=
      hasDerivAt_original_variation_timeDerivative w hComplete h i hAccess.1 hAccess.2
    rw [geodesicAcceleration_eq_complexCoefficient] at hD
    have hZa : ContDiffAt ℝ ∞ Z (a, 0) :=
      contDiffAt_original_exponential_variation w h i hAccess.1 hAccess.2
    exact ⟨hD, hasDerivAt_variation_transverse_time hZa,
      original_chart_angular_field_eq w hComplete hw h i hAccess'.1 hAccess'.2 hUnit⟩
  have hS := hasDerivAt_scalarJacobi_of_normal_factor hϕ hb hVnonzero hz hLocal hJ₁
  have hSpeed : w.weight i (z t) * ‖V t‖ ^ 2 = 1 :=
    original_chart_angular_unit_speed w hComplete hw h i hv hp hUnit
  rw [laplacian_halfLogWeight_eq_curvature w i hzt] at hS
  have hCoeff : b t * ‖V t‖ ^ 2 * (-(localCurvature w i (z t)) * w.weight i (z t)) =
      -localCurvature w i (z t) * b t := by
    calc
      b t * ‖V t‖ ^ 2 * (-(localCurvature w i (z t)) * w.weight i (z t)) =
        -localCurvature w i (z t) * b t * (w.weight i (z t) * ‖V t‖ ^ 2) := by ring
      _ = -localCurvature w i (z t) * b t := by rw [hSpeed, mul_one]
  rw [hCoeff] at hS
  simpa only [z, Z, originalNormalVariation, zero_smul, add_zero] using hS

/-- The angular Jacobi coefficient starts at zero and its derivative at zero
is one. This uses the literal original initial-velocity chart. -/
theorem original_chart_angular_jacobi_initial (hComplete : GeodesicallyComplete w)
    {p : M} {r : ℝ} (h : IsSmoothExponentialRadius w p r)
    {v : ℂ} (hv0 : v ≠ 0) :
    let b := normalAngularCoefficientInChart w p v (chartIndex A p)
    b 0 = 0 ∧ HasDerivAt b 1 0 := by
  intro b
  let i := chartIndex A p
  let u := I * v
  let Z := originalNormalVariation w p v u i
  let V (a : ℝ) := variationTimeDerivative Z (a, 0)
  let J (a : ℝ) := variationTransverseDerivative Z (a, 0)
  have hBall : (0 : ℂ) ∈ (tangentBall w p r : Set ℂ) := by
    rw [mem_tangentBall_iff_physical_norm, norm_zero, mul_zero]
    exact h.1
  have hAccess (s : ℝ) : (0 : ℝ) • (v + s • u) ∈ (tangentBall w p r : Set ℂ) := by
    simpa only [zero_smul] using hBall
  have hSource (s : ℝ) :
      exponential w p ((0 : ℝ) • (v + s • u)) ∈ (A.chart i).source := by
    rw [zero_smul, original_exponential_zero w hComplete]
    exact chartIndex_mem A p
  have hZ : ContDiffAt ℝ ∞ Z (0, 0) :=
    contDiffAt_original_exponential_variation w h i (hAccess 0) (hSource 0)
  have hVeq (s : ℝ) : variationTimeDerivative Z (0, s) = v + s • u := by
    have hLine := (initialGeodesic_original_exponential_line w hComplete p (v + s • u)).2.2
    exact (original_variation_timeDerivative w h i (hAccess s) (hSource s)).trans hLine
  have hV0 : V 0 = v := by
    simpa only [zero_smul, add_zero] using hVeq 0
  have hJconst : (fun s : ℝ ↦ Z (0, s)) = fun _ ↦ (A.chart i) p := by
    funext s
    simp only [Z, originalNormalVariation, zero_smul, original_exponential_zero w hComplete]
  have hJ0 : J 0 = 0 := by
    have hDer := hasDerivAt_variationTransverse (hZ.differentiableAt (by simp))
    rw [hJconst] at hDer
    exact hDer.unique (hasDerivAt_const 0 ((A.chart i) p))
  have hDiff : HasDerivAt (fun s : ℝ ↦ v + s • u) u 0 := by
    simpa only [id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add v
  have hMixed := hasDerivAt_variation_transverse_time hZ
  have hDerivV := hasDerivAt_variationTransverse
    ((contDiffAt_variationTimeDerivative hZ).differentiableAt (by simp))
  have hMix : variationTransverseDerivative (variationTimeDerivative Z) (0, 0) = u :=
    hDerivV.unique (hDiff.congr_of_eventuallyEq (Filter.Eventually.of_forall hVeq))
  rw [hMix] at hMixed
  have hJ : HasDerivAt J u 0 := hMixed
  have hV := hasDerivAt_original_variation_timeDerivative w hComplete h i (hAccess 0) (hSource 0)
  have hIV : HasDerivAt (fun a ↦ I * V a)
      (I * geodesicAcceleration w i (Z (0, 0)) (V 0)) 0 := hV.const_mul I
  have hI0 : I * V 0 ≠ 0 := by rw [hV0]; exact mul_ne_zero I_ne_zero hv0
  have hQuot := hJ.fun_div hIV hI0
  have hQuot' : HasDerivAt (fun a ↦ J a / (I * V a)) 1 0 := by
    rw [hJ0, hV0, zero_mul, sub_zero] at hQuot
    have hN : I * v ≠ 0 := mul_ne_zero I_ne_zero hv0
    have hSlope : u * (I * v) / (I * v) ^ 2 = 1 := by
      change (I * v) * (I * v) / (I * v) ^ 2 = 1
      rw [← pow_two, div_self (pow_ne_zero 2 hN)]
    rwa [hSlope] at hQuot
  refine ⟨?_, ?_⟩
  · change (J 0 / (I * V 0)).re = 0
    rw [hJ0, zero_div, Complex.zero_re]
  · have hReal := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hQuot'
    change HasDerivAt b (1 : ℂ).re 0 at hReal
    simpa only [Complex.one_re] using hReal

end WP.V5.Geometry.ConformalNormal.MetricConstruction
