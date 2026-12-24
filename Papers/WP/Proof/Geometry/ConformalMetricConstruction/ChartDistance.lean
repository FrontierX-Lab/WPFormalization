import Papers.WP.Proof.Geometry.ConformalMetricConstruction.CurveReparametrization
import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import Mathlib.Topology.Order.Compact

/-! Upper and lower bounds on the original length distance in a single conformal chart. -/

noncomputable section
set_option autoImplicit false
open Filter MeasureTheory Metric Set
open scoped ContDiff ENNReal Manifold Topology

namespace WP.V5.Geometry.ConformalNormal.MetricConstruction

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℂ, ℂ) ω M] {A : CountableAtlas M} (w : AtlasWeight M A)

private theorem isC1Curve_chartPullback (i : ℕ) {z : ℝ → ℂ}
    (hz : ContDiff ℝ 1 z) (hTarget : ∀ t, z t ∈ (A.chart i).target) :
    IsC1Curve A ((A.chart i).symm ∘ z) := by
  let e := A.chart i
  refine ⟨continuousOn_univ.mp
    (e.continuousOn_symm.comp hz.continuous.continuousOn (fun t _ ↦ hTarget t)), ?_⟩
  intro j
  let T := e.symm.trans (A.chart j)
  let S := (e.symm ∘ z) ⁻¹' (A.chart j).source
  have hT : ContDiffOn ℝ 1 (T : ℂ → ℂ) T.source :=
    ((analytic_chart_transition (A := A) i j).of_le
      (show (1 : ℕ∞ω) ≤ ω by simp)).restrict_scalars ℝ
  change ContDiffOn ℝ 1 ((T : ℂ → ℂ) ∘ z) S
  apply hT.comp hz.contDiffOn
  intro t ht
  rw [OpenPartialHomeomorph.trans_source]
  exact ⟨hTarget t, ht⟩

/-- Pull back the straight segment through the actual chart by a stationary
unit-interval parameter, and bound the original distance using the original
weight on that segment. -/
theorem original_intrinsicEDist_le_chart_dist (i : ℕ) {p q : M}
    (hp : p ∈ (A.chart i).source) (hq : q ∈ (A.chart i).source)
    {R b : ℝ} (_hR : 0 ≤ R) (_hb : 0 ≤ b)
    (hInside : closedBall ((A.chart i) p) R ⊆ (A.chart i).target)
    (hBound : ∀ z ∈ closedBall ((A.chart i) p) R, w.weight i z ≤ b)
    (hClose : dist ((A.chart i) q) ((A.chart i) p) ≤ R) :
    intrinsicEDist w p q ≤ ENNReal.ofReal (Real.sqrt b * dist ((A.chart i) p) ((A.chart i) q)) := by
  let e := A.chart i
  let z₀ := e p
  let v := e q - z₀
  let φ : ℝ → ℝ := Real.smoothTransition
  let z (t : ℝ) := z₀ + φ t • v
  let γ : ℝ → M := e.symm ∘ z
  have hV : ‖v‖ ≤ R := by simpa only [v, z₀, dist_eq_norm] using hClose
  have hZ (t : ℝ) : z t ∈ closedBall z₀ R := by
    rw [mem_closedBall, dist_eq_norm]
    change ‖z₀ + φ t • v - z₀‖ ≤ R
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (Real.smoothTransition.nonneg t)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one t)).trans hV
  have hφ : ContDiff ℝ ∞ φ := Real.smoothTransition.contDiff
  have hzSmooth : ContDiff ℝ ∞ z := contDiff_const.add (hφ.smul contDiff_const)
  have hγ : IsC1Curve A γ :=
    isC1Curve_chartPullback i (hzSmooth.of_le (by simp : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω)))
      (fun t ↦ hInside (hZ t))
  have hγ0 : γ 0 = p := by simp [γ, z, φ, z₀, e.left_inv hp]
  have hγ1 : γ 1 = q := by
    simp only [γ, z, φ, Function.comp_apply, Real.smoothTransition.one, one_smul, v,
      add_comm z₀ (e q - z₀), sub_add_cancel, e.left_inv hq]
  have hWhole (t : ℝ) : (e ∘ γ) t = z t := e.right_inv (hInside (hZ t))
  have hDerivative (t : ℝ) : fderiv ℝ z t (1 : ℝ) = deriv φ t • v := by
    let L : ℝ →L[ℝ] ℂ := ContinuousLinearMap.toSpanSingleton ℝ v
    have hD := L.hasFDerivAt.comp_hasDerivAt t ((hφ.differentiable (by simp) t).hasDerivAt)
    have hDA : HasDerivAt z (deriv φ t • v) t := by
      simpa [z, L, Function.comp_def] using hD.const_add z₀
    exact hDA.hasFDerivAt.fderiv ▸ by simp
  have hDerivNonneg (t : ℝ) : 0 ≤ deriv φ t := Real.smoothTransition.monotone.deriv_nonneg
  have hSpeed (t : ℝ) : curveSpeed w γ t ≤ (Real.sqrt b * ‖v‖) * deriv φ t := by
    rw [curveSpeed_eq_in_chart w hγ (e.map_target (hInside (hZ t))),
      show (e ∘ γ) = z from funext hWhole, hDerivative]
    change coordinateSpeed w i (e (γ t)) (deriv φ t • v) ≤ _
    rw [show e (γ t) = z t from hWhole t]
    unfold coordinateSpeed
    rw [norm_smul, Real.norm_of_nonneg (hDerivNonneg t)]
    calc
      _ ≤ Real.sqrt b * (deriv φ t * ‖v‖) := mul_le_mul_of_nonneg_right
        (Real.sqrt_le_sqrt (hBound _ (hZ t))) (mul_nonneg (hDerivNonneg t) (norm_nonneg _))
      _ = _ := by ring
  have hIntDeriv : IntervalIntegrable (deriv φ) volume 0 1 :=
    (hφ.continuous_deriv (by simp)).intervalIntegrable _ _
  have hInt : (∫ t in (0 : ℝ)..1, curveSpeed w γ t) ≤ Real.sqrt b * ‖v‖ := by
    calc
      _ ≤ ∫ t in (0 : ℝ)..1, (Real.sqrt b * ‖v‖) * deriv φ t :=
        intervalIntegral.integral_mono_on zero_le_one
          ((continuous_curveSpeed w hγ).intervalIntegrable _ _) (hIntDeriv.const_mul _)
          (fun t _ ↦ hSpeed t)
      _ = _ := by
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_deriv_eq_sub
          (fun t _ ↦ hφ.differentiable (by simp) t) hIntDeriv]
        simp [φ]
  refine (intrinsicEDist_le_curveLength w hγ hγ0 hγ1).trans ?_
  rw [original_curveLength_eq_intervalIntegral w hγ, dist_comm (e p) (e q), dist_eq_norm]
  exact ENNReal.ofReal_le_ofReal hInt

end WP.V5.Geometry.ConformalNormal.MetricConstruction

noncomputable section
set_option autoImplicit false
open Filter MeasureTheory Metric Set
open scoped ContDiff ENNReal Manifold Topology

namespace WP.V5.Geometry.ConformalNormal.MetricConstruction

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [T2Space M]
  [IsManifold 𝓘(ℂ, ℂ) ω M] {A : CountableAtlas M} (w : AtlasWeight M A)

/-- Any original globally C¹ competitor leaving this actual chart ball
must spend at least the lower weight times the Euclidean radius in its
initial portion through the original chart. -/
theorem original_curveLength_lower_of_exits_chart (i : ℕ) {p : M} (hp : p ∈ (A.chart i).source)
    {r m : ℝ} (hr : 0 < r) (_hm : 0 ≤ m)
    (hInside : closedBall ((A.chart i) p) r ⊆ (A.chart i).target)
    (hWeight : ∀ z ∈ closedBall ((A.chart i) p) r, m ≤ w.weight i z)
    {γ : ℝ → M} (hγ : IsC1Curve A γ) (hγ₀ : γ 0 = p)
    (hOut : γ 1 ∉ (A.chart i).symm '' ball ((A.chart i) p) r) :
    ENNReal.ofReal (Real.sqrt m * r) ≤ curveLength w γ := by
  let e := A.chart i
  let z₀ := e p
  let B := ball z₀ r
  let K := closedBall z₀ r
  let V := e.symm '' B
  let C := e.symm '' K
  have hBK : B ⊆ K := ball_subset_closedBall
  have hO : IsOpen V := e.isOpen_image_symm_of_subset_target isOpen_ball (hBK.trans hInside)
  have hC : IsCompact C := (isCompact_closedBall z₀ r).image_of_continuousOn
    (e.continuousOn_symm.mono hInside)
  have hPC : p ∈ V := ⟨z₀, mem_ball_self hr, e.left_inv hp⟩
  let E := Icc (0 : ℝ) 1 ∩ γ ⁻¹' Vᶜ
  have hE : IsCompact E := isCompact_Icc.inter_right (hO.isClosed_compl.preimage hγ.1)
  have hOne : (1 : ℝ) ∈ E := ⟨⟨zero_le_one, le_rfl⟩, hOut⟩
  obtain ⟨t, hT⟩ := hE.exists_isLeast ⟨1, hOne⟩
  have ht₀ : 0 < t := by
    obtain ⟨⟨hNonneg, _⟩, hNo⟩ := hT.1
    refine lt_of_le_of_ne hNonneg ?_
    intro h
    apply hNo
    rw [← h, hγ₀]
    exact hPC
  have ht₁ : t ≤ 1 := hT.1.1.2
  have hPrior (s : ℝ) (hs₀ : 0 ≤ s) (hst : s < t) : γ s ∈ V := by
    by_contra h
    exact hst.not_ge (hT.2 ⟨⟨hs₀, hst.le.trans ht₁⟩, h⟩)
  have hLim : γ t ∈ closure V := by
    apply mem_closure_of_tendsto (hγ.1.continuousAt.continuousWithinAt (s := Iio t))
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds ht₀)] with s hst hs₀
    exact hPrior s hs₀.le hst
  have hSubVC : V ⊆ C := image_mono hBK
  have hCt : γ t ∈ C := closure_minimal hSubVC hC.isClosed hLim
  have hSeg (s : ℝ) (hs : s ∈ Icc (0 : ℝ) t) : γ s ∈ C := by
    rcases lt_or_eq_of_le hs.2 with h | rfl
    · exact hSubVC (hPrior s hs.1 h)
    · exact hCt
  have hMap (s : ℝ) (hs : s ∈ Icc (0 : ℝ) t) : γ s ∈ e.source ∧ e (γ s) ∈ K := by
    obtain ⟨z, hz, hzEq⟩ := hSeg s hs
    exact ⟨hzEq ▸ e.map_target (hInside hz), by rw [← hzEq, e.right_inv (hInside hz)]; exact hz⟩
  let z := e ∘ γ
  have hNorm : ‖z t - z 0‖ = r := by
    have hBall := (hMap t ⟨ht₀.le, le_rfl⟩).2
    rw [mem_closedBall, dist_eq_norm] at hBall
    have hNot : e (γ t) ∉ B := fun hBt ↦ hT.1.2
      ⟨e (γ t), hBt, e.left_inv (hMap t ⟨ht₀.le, le_rfl⟩).1⟩
    have hLower : r ≤ ‖e (γ t) - z₀‖ := by
      simpa [B, mem_ball, dist_eq_norm, not_lt] using hNot
    change ‖e (γ t) - e (γ 0)‖ = r
    rw [hγ₀]
    exact le_antisymm hBall hLower
  have hZD : ContDiffOn ℝ 1 z (Icc (0 : ℝ) t) :=
    (hγ.2 i).mono (fun s hs ↦ (hMap s hs).1)
  have hDist : ENNReal.ofReal r ≤ ∫⁻ s in Icc (0 : ℝ) t, ‖deriv z s‖ₑ := by
    rw [← hNorm, ofReal_norm]
    exact enorm_sub_le_lintegral_deriv_of_contDiffOn_Icc hZD ht₀.le
  have hLowerSpeed (s : ℝ) (hs : s ∈ Icc (0 : ℝ) t) :
      ENNReal.ofReal (Real.sqrt m) * ‖deriv z s‖ₑ ≤ ENNReal.ofReal (curveSpeed w γ s) := by
    have hFixed := curveSpeed_eq_in_chart w hγ (hMap s hs).1
    rw [hFixed]
    change _ ≤ ENNReal.ofReal (coordinateSpeed w i (z s) (deriv z s))
    rw [← ofReal_norm, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (Real.sqrt_le_sqrt (hWeight _ (hMap s hs).2)) (norm_nonneg _))
  rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  calc
    _ ≤ ENNReal.ofReal (Real.sqrt m) * ∫⁻ s in Icc (0 : ℝ) t, ‖deriv z s‖ₑ := by gcongr
    _ = ∫⁻ s in Icc (0 : ℝ) t, ENNReal.ofReal (Real.sqrt m) * ‖deriv z s‖ₑ :=
      (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
    _ ≤ ∫⁻ s in Icc (0 : ℝ) t, ENNReal.ofReal (curveSpeed w γ s) :=
      setLIntegral_mono_ae' measurableSet_Icc (ae_of_all _ fun s hs ↦ hLowerSpeed s hs)
    _ ≤ curveLength w γ :=
      lintegral_mono' (Measure.restrict_mono (Icc_subset_Icc le_rfl ht₁) le_rfl) le_rfl

/-- The exact original metric lower bound, quantified over all of the
original C¹ curves with prescribed endpoint values. -/
theorem original_intrinsicEDist_lower_outside_chart (i : ℕ) {p q : M} (hp : p ∈ (A.chart i).source)
    {r m : ℝ} (hr : 0 < r) (hm : 0 ≤ m)
    (hInside : closedBall ((A.chart i) p) r ⊆ (A.chart i).target)
    (hWeight : ∀ z ∈ closedBall ((A.chart i) p) r, m ≤ w.weight i z)
    (hq : q ∉ (A.chart i).symm '' ball ((A.chart i) p) r) :
    ENNReal.ofReal (Real.sqrt m * r) ≤ intrinsicEDist w p q := by
  simp only [intrinsicEDist, le_iInf_iff]
  intro γ hγ h0 h1
  exact original_curveLength_lower_of_exits_chart w i hp hr hm hInside hWeight hγ h0
    (by simpa only [h1] using hq)

end WP.V5.Geometry.ConformalNormal.MetricConstruction
