import Papers.WP.Proof.Geometry.ConformalMetricConstruction.NormalCoordinates.NormalVariationGeodesic
import Mathlib.Analysis.Calculus.MeanValue

/-! The Gauss lemma for the actual normal exponential of the original conformal atlas. -/

noncomputable section
set_option autoImplicit false
open Filter Function Metric Set
open scoped ComplexConjugate ContDiff InnerProductSpace Manifold Topology

namespace WP.V5.Geometry.ConformalNormal.MetricConstruction

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  {A : CountableAtlas M} (w : AtlasWeight M A)

private theorem inner_complex_mul_mul (c v u : ℂ) :
    ⟪c * v, c * u⟫_ℝ = ‖c‖ ^ 2 * ⟪v, u⟫_ℝ := by
  simp only [Complex.inner, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

private theorem original_transition_source {q : M} {i j : ℕ}
    (hi : q ∈ (A.chart i).source) (hj : q ∈ (A.chart j).source) :
    (A.chart i) q ∈ ((A.chart i).symm.trans (A.chart j)).source := by
  rw [OpenPartialHomeomorph.trans_source]
  refine ⟨(A.chart i).map_source hi, ?_⟩
  change (A.chart i).symm ((A.chart i) q) ∈ (A.chart j).source
  rwa [(A.chart i).left_inv hi]

/-- The original weighted pairing is invariant under the actual transition
map, for both time and transverse derivatives. -/
theorem original_coordinateInner_transition {q : M} {i j : ℕ}
    (hi : q ∈ (A.chart i).source) (hj : q ∈ (A.chart j).source) (v u : ℂ) :
    let d := deriv ((A.chart i).symm.trans (A.chart j)) ((A.chart i) q)
    coordinateInner w i ((A.chart i) q) v u =
      coordinateInner w j ((A.chart j) q) (d * v) (d * u) := by
  intro d
  have hw := w.transition i j ((A.chart i) q) (original_transition_source hi hj)
  rw [(A.chart i).left_inv hi] at hw
  unfold coordinateInner
  rw [inner_complex_mul_mul, hw]
  ring

variable [IsManifold 𝓘(ℂ, ℂ) ω M]

theorem normal_variation_totalDerivative_transition {p : M} {r : ℝ}
    (h : IsSmoothExponentialRadius w p r) {i j : ℕ} {v u : ℂ} {t s : ℝ}
    (hv : t • (v + s • u) ∈ (tangentBall w p r : Set ℂ))
    (hi : exponential w p (t • (v + s • u)) ∈ (A.chart i).source)
    (hj : exponential w p (t • (v + s • u)) ∈ (A.chart j).source) (a : ℝ × ℝ) :
    fderiv ℝ (originalNormalVariation w p v u j) (t, s) a =
      deriv ((A.chart i).symm.trans (A.chart j)) (originalNormalVariation w p v u i (t, s)) *
        fderiv ℝ (originalNormalVariation w p v u i) (t, s) a := by
  let Zi := originalNormalVariation w p v u i
  let Zj := originalNormalVariation w p v u j
  let e := A.chart i
  let E := A.chart j
  let T := e.symm.trans E
  have hSource : Zi (t, s) ∈ T.source := original_transition_source hi hj
  have hComplex : DifferentiableAt ℂ T (Zi (t, s)) :=
    ((analytic_chart_transition (A := A) i j).differentiableOn (by simp) _ hSource).differentiableAt
      (T.open_source.mem_nhds hSource)
  have hZ : ContDiffAt ℝ ∞ Zi (t, s) := contDiffAt_original_exponential_variation w h i hv hi
  have hEq : Zj =ᶠ[𝓝 (t, s)] (T : ℂ → ℂ) ∘ Zi := by
    filter_upwards [eventually_original_variation_mem w h i hv hi] with x hx
    change E (exponential w p (x.1 • (v + x.2 • u))) =
      E (e.symm (e (exponential w p (x.1 • (v + x.2 • u)))))
    rw [e.left_inv hx.2]
  change fderiv ℝ Zj (t, s) a = deriv T (Zi (t, s)) * fderiv ℝ Zi (t, s) a
  rw [hEq.fderiv_eq, fderiv_comp (t, s) (hComplex.restrictScalars ℝ)
    (hZ.differentiableAt (by simp)), ContinuousLinearMap.comp_apply,
    real_fderiv_holomorphic_mul hComplex]
  simp [smul_eq_mul, mul_comm]

/-- The variation pairing may be computed using any original chart at its
actual endpoint, with no choice of parallel transport. -/
theorem original_variation_gauss_pair_eq_in_chart {p : M} {r : ℝ}
    (h : IsSmoothExponentialRadius w p r) {i j : ℕ} {v u : ℂ} {t s : ℝ}
    (hv : t • (v + s • u) ∈ (tangentBall w p r : Set ℂ))
    (hi : exponential w p (t • (v + s • u)) ∈ (A.chart i).source)
    (hj : exponential w p (t • (v + s • u)) ∈ (A.chart j).source) :
    let Zi := originalNormalVariation w p v u i
    let Zj := originalNormalVariation w p v u j
    coordinateInner w i (Zi (t, s)) (variationTimeDerivative Zi (t, s))
      (variationTransverseDerivative Zi (t, s)) =
    coordinateInner w j (Zj (t, s)) (variationTimeDerivative Zj (t, s))
      (variationTransverseDerivative Zj (t, s)) := by
  intro Zi Zj
  rw [variationTimeDerivative, variationTransverseDerivative,
    variationTimeDerivative, variationTransverseDerivative]
  rw [normal_variation_totalDerivative_transition w h hv hi hj (1, 0),
    normal_variation_totalDerivative_transition w h hv hi hj (0, 1)]
  exact original_coordinateInner_transition w hi hj _ _

private def normalPair (p : M) (v u : ℂ) (t : ℝ) : ℝ :=
  let i := chartIndex A (exponential w p (t • v))
  let Z := originalNormalVariation w p v u i
  coordinateInner w i (Z (t, 0)) (variationTimeDerivative Z (t, 0))
    (variationTransverseDerivative Z (t, 0))

private theorem normalPair_eq_chart {p : M} {r : ℝ} (h : IsSmoothExponentialRadius w p r)
    {v u : ℂ} {i : ℕ} {t : ℝ} (hv : t • v ∈ (tangentBall w p r : Set ℂ))
    (hi : exponential w p (t • v) ∈ (A.chart i).source) :
    let Z := originalNormalVariation w p v u i
    normalPair w p v u t =
      coordinateInner w i (Z (t, 0)) (variationTimeDerivative Z (t, 0))
        (variationTransverseDerivative Z (t, 0)) := by
  have hj := chartIndex_mem A (exponential w p (t • v))
  exact original_variation_gauss_pair_eq_in_chart w h
    (by simpa only [zero_smul, add_zero] using hv)
    (by simpa only [zero_smul, add_zero] using hj)
    (by simpa only [zero_smul, add_zero] using hi)

private theorem normalPair_zero (hComplete : GeodesicallyComplete w) {p : M} {r : ℝ}
    (h : IsSmoothExponentialRadius w p r) (v u : ℂ) :
    normalPair w p v u 0 = 0 := by
  let i := chartIndex A p
  let Z := originalNormalVariation w p v u i
  have hv : (0 : ℝ) • v ∈ (tangentBall w p r : Set ℂ) := by
    rw [zero_smul, mem_tangentBall_iff_physical_norm, norm_zero, mul_zero]
    exact h.1
  have hi : exponential w p ((0 : ℝ) • v) ∈ (A.chart i).source := by
    rw [zero_smul, original_exponential_zero w hComplete]
    exact chartIndex_mem A p
  have hDiff : DifferentiableAt ℝ Z (0, 0) :=
    (contDiffAt_original_exponential_variation w h i
      (by simpa only [zero_smul, add_zero] using hv)
      (by simpa only [zero_smul, add_zero] using hi)).differentiableAt (by simp)
  have hConst : (fun s : ℝ ↦ Z (0, s)) = fun _ ↦ (A.chart i) p := by
    funext s
    simp only [Z, originalNormalVariation, zero_smul, original_exponential_zero w hComplete]
  have hD := hasDerivAt_variationTransverse hDiff
  rw [hConst] at hD
  have hZero := hD.unique (hasDerivAt_const 0 ((A.chart i) p))
  change variationTransverseDerivative Z (0, 0) = 0 at hZero
  have hEq := normalPair_eq_chart w h (u := u) hv hi
  rw [hEq]
  change coordinateInner w i (Z (0, 0)) (variationTimeDerivative Z (0, 0))
    (variationTransverseDerivative Z (0, 0)) = 0
  rw [hZero]
  simp [coordinateInner]

/-- The actual original radial variation is orthogonal to angular
variations, more generally the pairing is the exact seed pairing times time. -/
theorem original_variation_gauss_pair (hComplete : GeodesicallyComplete w)
    (hw : SmoothWeight M w) {p : M} {r : ℝ} (h : IsSmoothExponentialRadius w p r)
    (i : ℕ) {v u : ℂ} {t : ℝ} (hv : t • v ∈ (tangentBall w p r : Set ℂ))
    (hi : exponential w p (t • v) ∈ (A.chart i).source) :
    let Z := originalNormalVariation w p v u i
    coordinateInner w i (Z (t, 0)) (variationTimeDerivative Z (t, 0))
      (variationTransverseDerivative Z (t, 0)) =
        t * (pointWeight w p * ⟪v, u⟫_ℝ) := by
  intro Z
  let Q := normalPair w p v u
  let S : Set ℝ := (fun a : ℝ ↦ a • v) ⁻¹' (tangentBall w p r : Set ℂ)
  let a := pointWeight w p * ⟪v, u⟫_ℝ
  have hS : IsOpen S := (tangentBall w p r).isOpen.preimage (continuous_id.smul continuous_const)
  have hConv : Convex ℝ S := (convex_ball _ _).linear_preimage
    (ContinuousLinearMap.toSpanSingleton ℝ v).toLinearMap
  have hQ (b : ℝ) (hb : b ∈ S) : HasDerivAt Q a b := by
    have hb' : b • v ∈ (tangentBall w p r : Set ℂ) := hb
    let j := chartIndex A (exponential w p (b • v))
    let Y := originalNormalVariation w p v u j
    have hj := chartIndex_mem A (exponential w p (b • v))
    have hJ := hasDerivAt_original_variation_gauss_pair w hComplete hw h j (v := v) (u := u)
      (s := 0) (by simpa only [zero_smul, add_zero] using hb')
      (by simpa only [zero_smul, add_zero] using hj)
    have hJ' : HasDerivAt (fun c ↦ coordinateInner w j (Y (c, 0))
        (variationTimeDerivative Y (c, 0)) (variationTransverseDerivative Y (c, 0))) a b := by
      simpa only [coordinateInner, Y, a, zero_smul, add_zero] using hJ
    apply hJ'.congr_of_eventuallyEq
    have hLine : ContinuousAt (fun c : ℝ ↦ (c, (0 : ℝ))) b :=
      (continuous_id.prodMk continuous_const).continuousAt
    have hNear := hLine.tendsto.eventually
      (eventually_original_variation_mem w h j (v := v) (u := u) (s := 0)
        (by simpa only [zero_smul, add_zero] using hb')
        (by simpa only [zero_smul, add_zero] using hj))
    filter_upwards [hNear] with c hc
    change c • (v + (0 : ℝ) • u) ∈ (tangentBall w p r : Set ℂ) ∧
      exponential w p (c • (v + (0 : ℝ) • u)) ∈ (A.chart j).source at hc
    simp only [zero_smul, add_zero] at hc
    exact normalPair_eq_chart w h hc.1 hc.2
  let F (b : ℝ) := Q b - b * a
  have hF (b : ℝ) (hb : b ∈ S) : HasDerivAt F 0 b := by
    have hLin : HasDerivAt (fun c : ℝ ↦ c * a) a b := by
      simpa only [id_eq, one_mul] using (hasDerivAt_id b).mul_const a
    have hSub : HasDerivAt F (a - a) b := (hQ b hb).sub hLin
    simpa only [sub_self] using hSub
  have h0 : (0 : ℝ) ∈ S := by
    change (0 : ℝ) • v ∈ (tangentBall w p r : Set ℂ)
    rw [zero_smul, mem_tangentBall_iff_physical_norm, norm_zero, mul_zero]
    exact h.1
  have hConst : F t = F 0 := hS.is_const_of_deriv_eq_zero hConv.isPreconnected
    (fun b hb ↦ (hF b hb).differentiableAt.differentiableWithinAt)
    (fun b hb ↦ (hF b hb).deriv) hv h0
  have hQ0 : Q 0 = 0 := normalPair_zero w hComplete h v u
  have hEq : Q t = t * a := by
    change Q t - t * a = Q 0 - 0 * a at hConst
    rw [hQ0, zero_mul, sub_zero] at hConst
    exact sub_eq_zero.mp hConst
  exact (normalPair_eq_chart w h (u := u) hv hi).symm.trans hEq

/-- Gauss lemma for the differential of the literal original exponential,
read in the original atlas at its endpoint. -/
theorem original_exponential_gauss_lemma_of_smooth_radius (hComplete : GeodesicallyComplete w)
    (hw : SmoothWeight M w) {p : M} {r : ℝ} (h : IsSmoothExponentialRadius w p r)
    (i : ℕ) {v : ℂ} (u : ℂ) (hv : v ∈ (tangentBall w p r : Set ℂ))
    (hi : exponential w p v ∈ (A.chart i).source) :
    let F := (A.chart i) ∘ exponential w p
    coordinateInner w i (F v) (fderiv ℝ F v v) (fderiv ℝ F v u) =
      pointWeight w p * ⟪v, u⟫_ℝ := by
  intro F
  let Z := originalNormalVariation w p v u i
  have hv' : (1 : ℝ) • (v + (0 : ℝ) • u) ∈ (tangentBall w p r : Set ℂ) := by simpa using hv
  have hi' : exponential w p ((1 : ℝ) • (v + (0 : ℝ) • u)) ∈ (A.chart i).source := by
    simpa using hi
  have hDiff : DifferentiableAt ℝ Z (1, 0) :=
    (contDiffAt_original_exponential_variation w h i hv' hi').differentiableAt (by simp)
  have hF : DifferentiableAt ℝ F v :=
    (contDiffAt_original_exponential_on_smooth_radius w h i hv hi).differentiableAt (by simp)
  have hT : HasDerivAt (fun t : ℝ ↦ t • v) v 1 := by
    simpa only [id_eq, one_smul] using (hasDerivAt_id (1 : ℝ)).smul_const v
  have hU : HasDerivAt (fun s : ℝ ↦ v + s • u) u 0 := by
    simpa only [id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add v
  have hdT : HasDerivAt (fun t ↦ Z (t, 0)) (fderiv ℝ F v v) 1 := by
    have hF' : HasFDerivAt F (fderiv ℝ F v) ((1 : ℝ) • v) := by
      simpa only [one_smul] using hF.hasFDerivAt
    have hEq : (fun t ↦ Z (t, 0)) = F ∘ (fun t : ℝ ↦ t • v) := by
      funext t
      simp only [Z, originalNormalVariation, zero_smul, add_zero, F, Function.comp_apply]
    rw [hEq]
    exact hF'.comp_hasDerivAt 1 hT
  have hdU : HasDerivAt (fun s ↦ Z (1, s)) (fderiv ℝ F v u) 0 := by
    have hF' : HasFDerivAt F (fderiv ℝ F v) (v + (0 : ℝ) • u) := by
      simpa only [zero_smul, add_zero] using hF.hasFDerivAt
    have hEq : (fun s ↦ Z (1, s)) = F ∘ (fun s : ℝ ↦ v + s • u) := by
      funext s
      simp only [Z, originalNormalVariation, one_smul, F, Function.comp_apply]
    rw [hEq]
    exact hF'.comp_hasDerivAt 0 hU
  have hVT := (hasDerivAt_variationTime hDiff).unique hdT
  have hVU := (hasDerivAt_variationTransverse hDiff).unique hdU
  have hG := original_variation_gauss_pair w hComplete hw h i (u := u) (t := 1)
    (by simpa only [one_smul] using hv) (by simpa only [one_smul] using hi)
  change coordinateInner w i (Z (1, 0)) (variationTimeDerivative Z (1, 0))
    (variationTransverseDerivative Z (1, 0)) =
      1 * (pointWeight w p * ⟪v, u⟫_ℝ) at hG
  rw [hVT, hVU, one_mul] at hG
  simpa only [Z, originalNormalVariation, one_smul, zero_smul, add_zero, F, Function.comp_apply]
    using hG

theorem original_exponential_gauss_lemma (hComplete : GeodesicallyComplete w)
    (hw : SmoothWeight M w) {p : M} {r : ℝ} (h : IsNormalRadius w p r)
    (i : ℕ) {v : ℂ} (u : ℂ) (hv : v ∈ (tangentBall w p r : Set ℂ))
    (hi : exponential w p v ∈ (A.chart i).source) :
    let F := (A.chart i) ∘ exponential w p
    coordinateInner w i (F v) (fderiv ℝ F v v) (fderiv ℝ F v u) =
      pointWeight w p * ⟪v, u⟫_ℝ :=
  original_exponential_gauss_lemma_of_smooth_radius w hComplete hw
    (IsNormalRadius.smoothExponentialRadius w h) i u hv hi

end WP.V5.Geometry.ConformalNormal.MetricConstruction
