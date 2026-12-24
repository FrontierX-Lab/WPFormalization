import Papers.WP.Proof.Geometry.ConformalMetricConstruction.NormalCoordinates.NormalJacobiComparison
import Papers.WP.Proof.Geometry.ConformalMetricConstruction.NormalCoordinates.NormalFrameComparison

/-! Pointwise comparison of the actual normal exponential area and physical metric. -/

noncomputable section
set_option autoImplicit false
open Complex Function Metric Set
open scoped ContDiff Manifold

namespace WP.V5.Geometry.ConformalNormal.MetricConstruction

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) ω M]
  {A : CountableAtlas M} (w : AtlasWeight M A)

private theorem original_variation_derivatives_eq_exponential_fderiv
    {p : M} {r : ℝ} (h : IsSmoothExponentialRadius w p r) (i : ℕ)
    {v u : ℂ} {t : ℝ} (hv : t • v ∈ (tangentBall w p r : Set ℂ))
    (hi : exponential w p (t • v) ∈ (A.chart i).source) :
    let Z := originalNormalVariation w p v u i
    let L := fderiv ℝ ((A.chart i) ∘ exponential w p) (t • v)
    variationTimeDerivative Z (t, 0) = L v ∧
      variationTransverseDerivative Z (t, 0) = L (t • u) := by
  intro Z L
  let F := (A.chart i) ∘ exponential w p
  have hF : DifferentiableAt ℝ F (t • v) :=
    (contDiffAt_original_exponential_on_smooth_radius w h i hv hi).differentiableAt (by simp)
  have hZ : ContDiffAt ℝ ∞ Z (t, 0) :=
    contDiffAt_original_exponential_variation w h i
      (by simpa only [zero_smul, add_zero] using hv)
      (by simpa only [zero_smul, add_zero] using hi)
  have hT : HasDerivAt (fun a : ℝ ↦ a • v) v t := by
    simpa only [id_eq, one_smul] using (hasDerivAt_id t).smul_const v
  have hS : HasDerivAt (fun a : ℝ ↦ t • (v + a • u)) (t • u) 0 := by
    have hs : HasDerivAt (fun a : ℝ ↦ v + a • u) u 0 := by
      simpa only [id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add v
    exact hs.const_smul t
  have hTEq : (fun a ↦ Z (a, 0)) = F ∘ (fun a : ℝ ↦ a • v) := by
    funext a
    simp only [Z, originalNormalVariation, zero_smul, add_zero, F, comp_apply]
  have hSEq : (fun a ↦ Z (t, a)) = F ∘ (fun a : ℝ ↦ t • (v + a • u)) := rfl
  have hFT : HasDerivAt (fun a ↦ Z (a, 0)) (L v) t := by
    rw [hTEq]
    exact hF.hasFDerivAt.comp_hasDerivAt t hT
  have hFS : HasDerivAt (fun a ↦ Z (t, a)) (L (t • u)) 0 := by
    have hd : HasFDerivAt F L (t • (v + (0 : ℝ) • u)) := by
      simpa only [zero_smul, add_zero] using hF.hasFDerivAt
    rw [hSEq]
    exact hd.comp_hasDerivAt 0 hS
  have hd : DifferentiableAt ℝ Z (t, 0) := hZ.differentiableAt (by simp)
  exact ⟨(hasDerivAt_variationTime hd).unique hFT,
    (hasDerivAt_variationTransverse hd).unique hFS⟩

/-- The radial and angular derivatives of the actual exponential are
expressed in the original physical frame, before the first conjugate point
is determined by comparison. -/
theorem exists_original_exponential_radial_angular_frame
    (hComplete : GeodesicallyComplete w) (hw : SmoothWeight M w)
    {p : M} {r : ℝ} (h : IsSmoothExponentialRadius w p r)
    (i : ℕ) {v : ℂ} (hUnit : pointWeight w p * ‖v‖ ^ 2 = 1)
    {t : ℝ} (ht : 0 < t) (hv : t • v ∈ (tangentBall w p r : Set ℂ))
    (hi : exponential w p (t • v) ∈ (A.chart i).source) :
    let F := (A.chart i) ∘ exponential w p
    let L := fderiv ℝ F (t • v)
    let m := pointWeight w p
    let n := w.weight i (F (t • v))
    let B := originalNormalAngularCoefficient w p v t
    ∃ V : ℂ, L v = V ∧ L (I * v) = ((B / t : ℝ) : ℂ) * I * V ∧
      n * ‖V‖ ^ 2 = m * ‖v‖ ^ 2 := by
  intro F L m n B
  let Z := originalNormalVariation w p v (I * v) i
  let V := variationTimeDerivative Z (t, 0)
  let J := variationTransverseDerivative Z (t, 0)
  have hLocal := original_chart_angular_field_eq w hComplete hw h i hv hi hUnit
  have hGlobal := originalNormalAngularCoefficient_eq_in_chart w hComplete hw h i hv hi hUnit
  have hJ : J = (B : ℂ) * I * V := by
    rw [show B = normalAngularCoefficientInChart w p v i t from hGlobal]
    exact hLocal
  obtain ⟨hV, hAng⟩ :=
    original_variation_derivatives_eq_exponential_fderiv w h i (u := I * v) hv hi
  change V = L v at hV
  change J = L (t • (I * v)) at hAng
  rw [map_smul, Complex.real_smul, hJ] at hAng
  have hLJ : L (I * v) = ((B / t : ℝ) : ℂ) * I * V := by
    apply mul_left_cancel₀ (show (t : ℂ) ≠ 0 from Complex.ofReal_ne_zero.mpr ht.ne')
    rw [← hAng, Complex.ofReal_div]
    field_simp [Complex.ofReal_ne_zero.mpr ht.ne']
  have hSpeed := original_variation_squared_speed w hComplete hw h i (v := v) (u := I * v) (s := 0)
    (by simpa only [zero_smul, add_zero] using hv)
    (by simpa only [zero_smul, add_zero] using hi)
  have hE : n * ‖V‖ ^ 2 = m * ‖v‖ ^ 2 := by
    simpa only [Z, originalNormalVariation, zero_smul, add_zero, n, F, comp_apply] using hSpeed
  exact ⟨V, hV.symm, hLJ, hE⟩

/-- In the actual original normal chart, the weighted Jacobian at a positive
radial point has distortion at most ([1/2, 3/2]). The weighted squared
differential has distortion at most ([1/4, 9/4]). -/
theorem original_exponential_area_and_energy_comparison_along_unit
    (hComplete : GeodesicallyComplete w) (hw : SmoothWeight M w)
    {p : M} {r R K : ℝ} (h : IsNormalRadius w p r)
    (hR : 0 ≤ R) (hRr : R < r) (hK : 0 ≤ K) (hSmall : K * R ^ 2 ≤ 1 / 4)
    (hCurvature : ∀ i z, z ∈ (A.chart i).target → |localCurvature w i z| ≤ K)
    (i : ℕ) {v : ℂ} (hUnit : pointWeight w p * ‖v‖ ^ 2 = 1)
    {t : ℝ} (ht : 0 < t) (htR : t ≤ R)
    (hi : exponential w p (t • v) ∈ (A.chart i).source) :
    let F := (A.chart i) ∘ exponential w p
    let L := fderiv ℝ F (t • v)
    let m := pointWeight w p
    let n := w.weight i (F (t • v))
    (m / 2 ≤ n * |L.det| ∧ n * |L.det| ≤ 3 / 2 * m) ∧
    ∀ u : ℂ, m / 4 * ‖u‖ ^ 2 ≤ n * ‖L u‖ ^ 2 ∧
      n * ‖L u‖ ^ 2 ≤ 9 / 4 * m * ‖u‖ ^ 2 := by
  intro F L m n
  let B := originalNormalAngularCoefficient w p v t
  have hw₀ : 0 < m := pointWeight_pos w p
  have hw₁ : 0 < n := w.positive i _ ((A.chart i).map_source hi)
  have hVne : v ≠ 0 := by intro h; simp [h] at hUnit
  have hNorm : Real.sqrt m * ‖v‖ = 1 := by
    apply (sq_eq_sq₀ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) zero_le_one).mp
    simpa only [mul_pow, Real.sq_sqrt hw₀.le, one_pow] using hUnit
  have hv : t • v ∈ (tangentBall w p r : Set ℂ) := by
    rw [mem_tangentBall_iff_physical_norm, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.le]
    calc
      Real.sqrt m * (t * ‖v‖) = t * (Real.sqrt m * ‖v‖) := by ring
      _ < r := by rw [hNorm, mul_one]; exact htR.trans_lt hRr
  have hComp := (original_normal_angular_jacobi_comparison w hComplete hw (IsNormalRadius.smoothExponentialRadius w h) hR hRr hK hSmall
    hCurvature hUnit ⟨ht.le, htR⟩).2
  have hB₁ : 1 / 2 ≤ B / t := (le_div_iff₀ ht).mpr (by linarith [hComp.1])
  have hB₂ : B / t ≤ 3 / 2 := (div_le_iff₀ ht).mpr hComp.2
  obtain ⟨V, hV, hLJ, hE⟩ := exists_original_exponential_radial_angular_frame w hComplete hw
    (IsNormalRadius.smoothExponentialRadius w h) i hUnit ht hv hi
  obtain ⟨hDet, hMetric⟩ := normalFrame_area_and_energy_comparison hVne hw₀.le hw₁.le
    hV hLJ hE hB₁ hB₂
  refine ⟨?_, hMetric⟩
  change m / 2 ≤ n * |LinearMap.det L.toLinearMap| ∧
    n * |LinearMap.det L.toLinearMap| ≤ 3 / 2 * m
  rw [hDet]
  exact ⟨by nlinarith only [mul_le_mul_of_nonneg_left hB₁ hw₀.le],
    by nlinarith only [mul_le_mul_of_nonneg_left hB₂ hw₀.le]⟩

/-- The pointwise comparison in the literal original exponential chart for
every nonzero velocity within the chosen radius. -/
theorem original_exponential_area_and_energy_comparison
    (hComplete : GeodesicallyComplete w) (hw : SmoothWeight M w)
    {p : M} {r R K : ℝ} (h : IsNormalRadius w p r)
    (hR : 0 ≤ R) (hRr : R < r) (hK : 0 ≤ K) (hSmall : K * R ^ 2 ≤ 1 / 4)
    (hCurvature : ∀ i z, z ∈ (A.chart i).target → |localCurvature w i z| ≤ K)
    (i : ℕ) {x : ℂ} (hx : x ≠ 0)
    (hxR : Real.sqrt (pointWeight w p) * ‖x‖ ≤ R)
    (hi : exponential w p x ∈ (A.chart i).source) :
    let F := (A.chart i) ∘ exponential w p
    let L := fderiv ℝ F x
    let m := pointWeight w p
    let n := w.weight i (F x)
    (m / 2 ≤ n * |L.det| ∧ n * |L.det| ≤ 3 / 2 * m) ∧
    ∀ u : ℂ, m / 4 * ‖u‖ ^ 2 ≤ n * ‖L u‖ ^ 2 ∧
      n * ‖L u‖ ^ 2 ≤ 9 / 4 * m * ‖u‖ ^ 2 := by
  let t := Real.sqrt (pointWeight w p) * ‖x‖
  have ht : 0 < t := mul_pos (Real.sqrt_pos.mpr (pointWeight_pos w p)) (norm_pos_iff.mpr hx)
  let v := t⁻¹ • x
  have hEq : t • v = x := by simp only [v, smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
  have hS : t ^ 2 = pointWeight w p * ‖x‖ ^ 2 := by
    rw [show t = Real.sqrt (pointWeight w p) * ‖x‖ from rfl, mul_pow,
      Real.sq_sqrt (pointWeight_pos w p).le]
  have hUnit : pointWeight w p * ‖v‖ ^ 2 = 1 := by
    rw [show v = t⁻¹ • x from rfl, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr ht.le),
      mul_pow, mul_left_comm, ← hS, ← mul_pow, inv_mul_cancel₀ ht.ne', one_pow]
  have h := original_exponential_area_and_energy_comparison_along_unit w hComplete hw h
    hR hRr hK hSmall hCurvature i hUnit ht hxR (hEq ▸ hi)
  simpa only [hEq] using h

end WP.V5.Geometry.ConformalNormal.MetricConstruction
