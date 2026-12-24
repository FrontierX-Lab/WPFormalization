import Papers.WP.Proof.Geometry.ConformalMetricConstruction.Elementary
import Papers.WP.Proof.Geometry.ConformalRiemannianNormal.NPSTarget
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Exact physical path buffers for the original all-C¹ distance.
The cutoff is in the same metric as the measured balls being compared. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
open Set Filter MeasureTheory
open scoped Topology ENNReal ContDiff

namespace WP.V5.Geometry.ConformalNormal.MetricConstruction

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  {A : CountableAtlas M} (w : AtlasWeight M A)

/-- Restriction to a time segment, with its original Riemannian speed. -/
def curveSegmentLength (γ : ℝ → M) (a b : ℝ) : ℝ≥0∞ :=
  ∫⁻ t in Icc a b, ENNReal.ofReal (curveSpeed w γ t)

private lemma isC1Curve_affine {γ : ℝ → M} (hγ : IsC1Curve A γ) (a c : ℝ) :
    IsC1Curve A (γ ∘ fun t => a + c * t) := by
  have hAffine : ContDiff ℝ 1 (fun t : ℝ => a + c * t) :=
    contDiff_const.add (contDiff_const.mul contDiff_id)
  refine ⟨hγ.1.comp hAffine.continuous, fun i => ?_⟩
  exact (hγ.2 i).comp hAffine.contDiffOn (fun _ h => h)

private lemma curveSpeed_affine {γ : ℝ → M} (hγ : IsC1Curve A γ)
    (a c : ℝ) (hc : 0 ≤ c) (t : ℝ) :
    curveSpeed w (γ ∘ fun r => a + c * r) t =
      c * curveSpeed w γ (a + c * t) := by
  let s := a + c * t
  let i := chartIndex A (γ s)
  let φ : ℝ → ℝ := fun r => a + c * r
  have hmem : s ∈ γ ⁻¹' (A.chart i).source :=
    chartIndex_mem A (γ s)
  have hOpen := (A.chart i).open_source.preimage hγ.1
  have houter := ((hγ.2 i).contDiffAt (hOpen.mem_nhds hmem)).differentiableAt (by norm_num)
  have hInner : HasDerivAt φ c t := by
    simpa only [id_eq, mul_one] using ((hasDerivAt_id t).const_mul c).const_add a
  have hD := houter.hasFDerivAt.comp t hInner.hasFDerivAt
  have hderiv : fderiv ℝ ((A.chart i) ∘ (γ ∘ φ)) t 1 =
      c • fderiv ℝ ((A.chart i) ∘ γ) s 1 := by
    rw [show (A.chart i) ∘ (γ ∘ φ) = ((A.chart i) ∘ γ) ∘ φ from rfl, hD.fderiv]
    change fderiv ℝ ((A.chart i) ∘ γ) s ((1 : ℝ) • c) = _
    simpa only [one_smul, smul_eq_mul, mul_one, one_mul] using
      (fderiv ℝ ((A.chart i) ∘ γ) s).map_smul c (1 : ℝ)
  change coordinateSpeed w i ((A.chart i) (γ s))
    (fderiv ℝ ((A.chart i) ∘ (γ ∘ φ)) t 1) = _
  rw [hderiv]
  simp only [coordinateSpeed, curveSpeed, i, s, norm_smul, Real.norm_of_nonneg hc]
  ring

private theorem affine_integral_on_Icc (f : ℝ → ℝ≥0∞) (a c : ℝ) (hc : 0 < c) :
    ENNReal.ofReal c * (∫⁻ t in Icc (0 : ℝ) 1, f (a + c * t)) =
      ∫⁻ t in Icc a (a + c), f t := by
  let e := ((Homeomorph.mulLeft₀ c hc.ne').trans (Homeomorph.addLeft a)).toMeasurableEquiv
  have hPre : e ⁻¹' Icc a (a + c) = Icc (0 : ℝ) 1 := by
    ext t
    change (a ≤ a + c * t ∧ a + c * t ≤ a + c) ↔ (0 ≤ t ∧ t ≤ 1)
    simp only [le_add_iff_nonneg_right, add_le_add_iff_left]
    constructor
    · intro h
      constructor
      · apply le_of_not_gt
        intro ht
        exact (mul_neg_of_pos_of_neg hc ht).not_ge h.1
      · apply le_of_not_gt
        intro ht
        have hh := mul_lt_mul_of_pos_left ht hc
        exact (by simpa only [mul_one] using hh : c < c * t).not_ge h.2
    · intro h
      exact ⟨mul_nonneg hc.le h.1, mul_le_of_le_one_right hc.le h.2⟩
  have hMap : (volume : Measure ℝ).map e = (ENNReal.ofReal c)⁻¹ • volume := by
    change Measure.map ((fun t : ℝ => a + t) ∘ (fun t : ℝ => c * t)) volume = _
    have hAdd := measurePreserving_add_left (volume : Measure ℝ) a
    have hMul : Measurable (fun t : ℝ => c * t) := measurable_const.mul measurable_id
    rw [← Measure.map_map hAdd.measurable hMul,
      Real.map_volume_mul_left hc.ne', Measure.map_smul _ hAdd.measurable.aemeasurable,
      hAdd.map_eq, abs_of_pos (inv_pos.mpr hc), ENNReal.ofReal_inv_of_pos hc]
  have hRestrict : Measure.map e ((volume : Measure ℝ).restrict (Icc 0 1)) =
      (ENNReal.ofReal c)⁻¹ • volume.restrict (Icc a (a + c)) := by
    rw [← hPre, ← Measure.restrict_map e.measurable measurableSet_Icc, hMap,
      Measure.restrict_smul]
  change ENNReal.ofReal c * (∫⁻ t in Icc (0 : ℝ) 1, f (e t)) = _
  rw [← lintegral_map_equiv f e, hRestrict, lintegral_smul_measure, smul_eq_mul,
    ← mul_assoc, ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hc).ne'
      ENNReal.ofReal_ne_top, one_mul]

/-- The original global C¹ competitor class sees the exact segment
length by an affine reparametrization. -/
theorem intrinsicEDist_le_curveSegment {γ : ℝ → M} (hγ : IsC1Curve A γ)
    {a b : ℝ} (hab : a ≤ b) :
    intrinsicEDist w (γ a) (γ b) ≤ curveSegmentLength w γ a b := by
  rcases lt_or_eq_of_le hab with hlt | rfl
  · have hc : 0 < b - a := sub_pos.mpr hlt
    let φ : ℝ → ℝ := fun t => a + (b - a) * t
    have hLength : curveLength w (γ ∘ φ) = curveSegmentLength w γ a b := by
      unfold φ curveLength
      simp_rw [curveSpeed_affine w hγ a (b - a) hc.le, ENNReal.ofReal_mul hc.le]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      simpa only [curveSegmentLength, add_sub_cancel] using
        affine_integral_on_Icc (fun t => ENNReal.ofReal (curveSpeed w γ t)) a (b - a) hc
    apply (intrinsicEDist_le_curveLength w (isC1Curve_affine hγ a (b - a)) ?_ ?_).trans_eq hLength
    · simp
    · simp
  · rw [intrinsicEDist_self]
    exact bot_le

/-- A length competitor whose physical trace stays in the retained
part of the original weighted surface. -/
def intrinsicEDistWithin (U : Set M) (x y : M) : ℝ≥0∞ :=
  ⨅ γ : ℝ → M, ⨅ (_h : IsC1Curve A γ), ⨅ (_hx : γ 0 = x), ⨅ (_hy : γ 1 = y),
    ⨅ (_hU : MapsTo γ (Icc (0 : ℝ) 1) U), curveLength w γ

open WP.V5.MeasuredGeometry

/-- Nearly shortest genuine curves between points of the radius-R
ball stay in the same physical ball of radius `3 * R + ε`. No
geodesic minimizer or additional path type is required. -/
theorem exists_short_curve_in_original_buffer (X : ProperPointedMeasured)
    (G : ConformalRealization X) (p x y : X) {R ε : ℝ}
    (hx : dist x p ≤ R) (hy : dist y p ≤ R) (hε : 0 < ε) :
    letI := G.charts
    ∃ γ : ℝ → X, IsC1Curve G.atlas γ ∧ γ 0 = x ∧ γ 1 = y ∧
      curveLength G.weight γ < ENNReal.ofReal (dist x y + ε) ∧
      MapsTo γ (Icc (0 : ℝ) 1) (Metric.ball p (3 * R + ε)) := by
  let := G.charts
  have hCut : intrinsicEDist G.weight x y < ENNReal.ofReal (dist x y + ε) := by
    rw [← G.metric_eq]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (lt_add_of_pos_right _ hε)
  simp only [intrinsicEDist, iInf_lt_iff] at hCut
  obtain ⟨γ, hγ, h0, h1, hLen⟩ := hCut
  refine ⟨γ, hγ, h0, h1, hLen, ?_⟩
  intro t ht
  have hSub : Icc (0 : ℝ) t ⊆ Icc 0 1 := Icc_subset_Icc le_rfl ht.2
  have hSeg : intrinsicEDist G.weight x (γ t) ≤ curveLength G.weight γ := by
    rw [← h0]
    exact (intrinsicEDist_le_curveSegment G.weight hγ ht.1).trans
      (lintegral_mono' (Measure.restrict_mono hSub le_rfl) le_rfl)
  rw [← G.metric_eq] at hSeg
  have hNear : dist x (γ t) < dist x y + ε :=
    (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp (hSeg.trans_lt hLen)
  have hPair : dist x y ≤ 2 * R := by
    have hd := dist_triangle x p y
    rw [dist_comm p y] at hd
    linarith
  apply Metric.mem_ball.mpr
  have ht' := dist_triangle (γ t) x p
  rw [dist_comm (γ t) x] at ht'
  linarith

/-- A strict ambient buffer preserves the actual distance between all
points of the smaller rooted ball, even when outside paths are removed. -/
theorem intrinsicEDistWithin_eq_of_buffer (X : ProperPointedMeasured)
    (G : ConformalRealization X) (p x y : X) {R ρ : ℝ} (U : Set X)
    (hx : dist x p ≤ R) (hy : dist y p ≤ R) (hρ : 0 < ρ)
    (hU : Metric.ball p (3 * R + ρ) ⊆ U) :
    letI := G.charts
    intrinsicEDistWithin G.weight U x y = intrinsicEDist G.weight x y := by
  let := G.charts
  apply le_antisymm ?_ ?_
  · rw [← G.metric_eq]
    have ht : Tendsto (fun ε : ℝ => ENNReal.ofReal (dist x y + ε)) (𝓝[>] 0)
        (𝓝 (ENNReal.ofReal (dist x y))) := by
      have hCont : Continuous (fun ε : ℝ => ENNReal.ofReal (dist x y + ε)) :=
        ENNReal.continuous_ofReal.comp (continuous_const.add continuous_id)
      have hWithin := hCont.continuousAt (x := (0 : ℝ)) |>.continuousWithinAt (s := Ioi 0)
      change Tendsto _ (𝓝[>] 0) (𝓝 (ENNReal.ofReal (dist x y + 0))) at hWithin
      simpa only [add_zero] using hWithin
    apply ge_of_tendsto ht
    have hsmall : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < ρ :=
      nhdsWithin_le_nhds (gt_mem_nhds hρ)
    filter_upwards [self_mem_nhdsWithin, hsmall] with ε hε hερ
    obtain ⟨γ, hγ, h0, h1, hLen, hTrace⟩ :=
      exists_short_curve_in_original_buffer X G p x y hx hy hε
    have hTraceU : MapsTo γ (Icc (0 : ℝ) 1) U := hTrace.mono_right
      ((Metric.ball_subset_ball (by linarith)).trans hU)
    have hChosen : intrinsicEDistWithin G.weight U x y ≤ curveLength G.weight γ := by
      unfold intrinsicEDistWithin
      exact iInf_le_of_le γ (iInf_le_of_le hγ (iInf_le_of_le h0 (iInf_le_of_le h1
        (iInf_le _ hTraceU))))
    exact hChosen.trans hLen.le
  · simp only [intrinsicEDistWithin, le_iInf_iff]
    intro γ hγ h0 h1 _
    exact intrinsicEDist_le_curveLength G.weight hγ h0 h1

/-- The closed smaller ball and all of its internal distances are
unchanged by keeping only paths in a domain with the strict buffer. -/
theorem closedBall_eq_intrinsicWithin_and_same_pair_dist (X : ProperPointedMeasured)
    (G : ConformalRealization X) (p : X) {R ρ : ℝ} (U : Set X)
    (hR : 0 ≤ R) (hρ : 0 < ρ) (hU : Metric.ball p (3 * R + ρ) ⊆ U) :
    letI := G.charts
    {x | intrinsicEDistWithin G.weight U p x ≤ ENNReal.ofReal R} = Metric.closedBall p R ∧
      ∀ x ∈ Metric.closedBall p R, ∀ y ∈ Metric.closedBall p R,
        intrinsicEDistWithin G.weight U x y = ENNReal.ofReal (dist x y) := by
  let := G.charts
  have hp : dist p p ≤ R := by simpa only [dist_self] using hR
  constructor
  · ext x
    constructor
    · intro hx
      have hLower : intrinsicEDist G.weight p x ≤ intrinsicEDistWithin G.weight U p x := by
        simp only [intrinsicEDistWithin, le_iInf_iff]
        intro γ hγ h0 h1 _
        exact intrinsicEDist_le_curveLength G.weight hγ h0 h1
      have h := hLower.trans hx
      rw [← G.metric_eq] at h
      have ht := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
      rw [ENNReal.toReal_ofReal dist_nonneg, ENNReal.toReal_ofReal hR, dist_comm] at ht
      exact Metric.mem_closedBall.mpr ht
    · intro hx
      change intrinsicEDistWithin G.weight U p x ≤ ENNReal.ofReal R
      rw [intrinsicEDistWithin_eq_of_buffer X G p p x U hp (Metric.mem_closedBall.mp hx) hρ hU,
        ← G.metric_eq, dist_comm]
      exact ENNReal.ofReal_le_ofReal (Metric.mem_closedBall.mp hx)
  · intro x hx y hy
    rw [intrinsicEDistWithin_eq_of_buffer X G p x y U (Metric.mem_closedBall.mp hx)
      (Metric.mem_closedBall.mp hy) hρ hU, ← G.metric_eq]

end WP.V5.Geometry.ConformalNormal.MetricConstruction
