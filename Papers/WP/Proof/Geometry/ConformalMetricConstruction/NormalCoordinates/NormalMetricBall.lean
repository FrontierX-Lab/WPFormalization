import Papers.WP.Proof.Geometry.ConformalMetricConstruction.NormalCoordinates.NormalChartInverse
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! The image of an original normal velocity ball is precisely its actual
intrinsic metric ball. -/

noncomputable section
set_option autoImplicit false
open Filter Function MeasureTheory Metric Set
open scoped ContDiff ENNReal InnerProductSpace Manifold Topology

namespace WP.V5.Geometry.ConformalNormal.MetricConstruction

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [T2Space M]
  [IsManifold 𝓘(ℂ, ℂ) ω M] {A : CountableAtlas M} (w : AtlasWeight M A)

omit [T2Space M] in
private theorem contDiffAt_original_inverse_comp_curve {W : TopologicalSpace.Opens M} {B : M → ℂ}
    (hB : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ B W)
    {γ : ℝ → M} (hγ : IsC1Curve A γ) {t : ℝ} (ht : γ t ∈ W) :
    ContDiffAt ℝ 1 (B ∘ γ) t :=
  ((((hB (γ t) ht).contMDiffAt (W.isOpen.mem_nhds ht)).of_le (by simp)).comp
    t (contMDiff_original_curve hγ t)).contDiffAt

omit [T2Space M] in
private theorem contDiffAt_regularized_radial_distance {W : TopologicalSpace.Opens M} {B : M → ℂ}
    (hB : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ B W)
    {γ : ℝ → M} (hγ : IsC1Curve A γ) {t : ℝ} (ht : γ t ∈ W)
    {p : M} {δ : ℝ} (hδ : 0 < δ) :
    ContDiffAt ℝ 1 (fun s ↦ Real.sqrt (δ ^ 2 + pointWeight w p * ‖B (γ s)‖ ^ 2)) t := by
  let z := B ∘ γ
  have hZ : ContDiffAt ℝ 1 z t := contDiffAt_original_inverse_comp_curve hB hγ ht
  have hF : ContDiffAt ℝ 1 (fun s ↦ δ ^ 2 + pointWeight w p * ‖z s‖ ^ 2) t :=
    contDiffAt_const.add (contDiffAt_const.mul (hZ.norm_sq ℝ))
  exact hF.sqrt (by positivity [pointWeight_pos w p])

omit [T2Space M] in
/-- The derivative of a smooth regularization of the original normal distance
is bounded by the actual physical curve speed. -/
theorem original_regularized_radial_deriv_le_curveSpeed
    (hComplete : GeodesicallyComplete w) (hw : SmoothWeight M w)
    {p : M} {r : ℝ} (h : IsNormalRadius w p r)
    {W : TopologicalSpace.Opens M} {B : M → ℂ}
    (hB : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ B W)
    (hBU : MapsTo B W (tangentBall w p r)) (hinv : RightInvOn B (exponential w p) W)
    {γ : ℝ → M} (hγ : IsC1Curve A γ) {t : ℝ} (ht : γ t ∈ W) {δ : ℝ} (hδ : 0 < δ) :
    |deriv (fun s ↦ Real.sqrt (δ ^ 2 + pointWeight w p * ‖B (γ s)‖ ^ 2)) t| ≤ curveSpeed w γ t := by
  let i := chartIndex A (γ t)
  let e := A.chart i
  let m := pointWeight w p
  let n := w.weight i (e (γ t))
  let z := B ∘ γ
  let x := z t
  let v := deriv z t
  let F := e ∘ exponential w p
  let L := fderiv ℝ F x
  let H (s : ℝ) := δ ^ 2 + m * ‖z s‖ ^ 2
  have hi := chartIndex_mem A (γ t)
  have hn : 0 < n := w.positive i _ (e.map_source hi)
  have hm : 0 < m := pointWeight_pos w p
  have hH : 0 < H t := by dsimp [H]; positivity
  obtain ⟨hZ, hV⟩ := original_curve_velocity_eq_exp_fderiv w h hB hBU hinv hγ i ht hi
  change fderiv ℝ (e ∘ γ) t 1 = L v at hV
  have hD : HasDerivAt z v t := (hZ.differentiableAt (by simp)).hasDerivAt
  have hHH : HasDerivAt H (m * (2 * ⟪x, v⟫_ℝ)) t := (hD.norm_sq.const_mul m).const_add _
  have hDist : deriv (fun s ↦ Real.sqrt (δ ^ 2 + pointWeight w p * ‖B (γ s)‖ ^ 2)) t =
      (m * ⟪x, v⟫_ℝ) / Real.sqrt (H t) := by
    have hD := (hHH.sqrt hH.ne').deriv
    change deriv (fun s ↦ Real.sqrt (δ ^ 2 + pointWeight w p * ‖B (γ s)‖ ^ 2)) t =
      m * (2 * ⟪x, v⟫_ℝ) / (2 * Real.sqrt (H t)) at hD
    rw [hD]
    field_simp [(Real.sqrt_pos.mpr hH).ne']
  have hIn : exponential w p x ∈ e.source := by
    change exponential w p (B (γ t)) ∈ e.source
    rw [hinv ht]
    exact hi
  have hG := original_exponential_gauss_lemma w hComplete hw h i v (hBU ht) hIn
  have hG' : n * ⟪L x, L v⟫_ℝ = m * ⟪x, v⟫_ℝ := by
    change coordinateInner w i (e (exponential w p (B (γ t)))) (L x) (L v) =
      m * ⟪x, v⟫_ℝ at hG
    rw [hinv ht] at hG
    exact hG
  have hRad := original_exponential_radial_norm w hComplete hw h i (hBU ht) hIn
  have hRad' : Real.sqrt n * ‖L x‖ = Real.sqrt m * ‖x‖ := by
    change coordinateSpeed w i (e (exponential w p (B (γ t)))) (L x) =
      Real.sqrt m * ‖x‖ at hRad
    rw [hinv ht] at hRad
    exact hRad
  have hSpeed : curveSpeed w γ t = Real.sqrt n * ‖L v‖ := by
    rw [curveSpeed_eq_in_chart w hγ hi, hV]
    rfl
  have hSqrt : Real.sqrt m * ‖x‖ ≤ Real.sqrt (H t) := by
    apply (sq_le_sq₀ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) (Real.sqrt_nonneg _)).mp
    rw [mul_pow, Real.sq_sqrt hm.le, Real.sq_sqrt hH.le]
    change m * ‖x‖ ^ 2 ≤ δ ^ 2 + m * ‖x‖ ^ 2
    linarith only [sq_nonneg δ]
  rw [hDist, ← hG', abs_div, abs_mul, abs_of_nonneg hn.le,
    abs_of_nonneg (Real.sqrt_nonneg _), div_le_iff₀ (Real.sqrt_pos.mpr hH)]
  calc
    n * |⟪L x, L v⟫_ℝ| ≤ n * (‖L x‖ * ‖L v‖) :=
      mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) hn.le
    _ = (Real.sqrt n * ‖L x‖) * (Real.sqrt n * ‖L v‖) := by
      calc
        n * (‖L x‖ * ‖L v‖) = (Real.sqrt n) ^ 2 * (‖L x‖ * ‖L v‖) := by
          rw [Real.sq_sqrt hn.le]
        _ = _ := by ring
    _ = (Real.sqrt m * ‖x‖) * curveSpeed w γ t := by rw [hRad', ← hSpeed]
    _ ≤ curveSpeed w γ t * Real.sqrt (H t) := by
      rw [mul_comm (curveSpeed w γ t)]
      exact mul_le_mul_of_nonneg_right hSqrt (by rw [hSpeed]; positivity)

omit [T2Space M] in
private theorem original_normal_curveLength_prefix_lower
    (hComplete : GeodesicallyComplete w) (hw : SmoothWeight M w)
    {p : M} {r : ℝ} (h : IsNormalRadius w p r)
    {W : TopologicalSpace.Opens M} {B : M → ℂ}
    (hB : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ B W)
    (hBU : MapsTo B W (tangentBall w p r)) (hinv : RightInvOn B (exponential w p) W)
    {γ : ℝ → M} (hγ : IsC1Curve A γ) {T : ℝ} (hT : 0 ≤ T)
    (hSeg : MapsTo γ (Icc 0 T) W) (h0 : B (γ 0) = 0) :
    Real.sqrt (pointWeight w p) * ‖B (γ T)‖ ≤ ∫ s in (0 : ℝ)..T, curveSpeed w γ s := by
  apply le_of_forall_pos_le_add
  intro δ hδ
  let m := pointWeight w p
  let F (s : ℝ) := Real.sqrt (δ ^ 2 + m * ‖B (γ s)‖ ^ 2)
  let U := γ ⁻¹' (W : Set M)
  have hOpen : IsOpen U := W.isOpen.preimage hγ.1
  have hF (s : ℝ) (hs : s ∈ U) : ContDiffAt ℝ 1 F s :=
    contDiffAt_regularized_radial_distance w hB hγ hs hδ
  have hFD : ContDiffOn ℝ 1 F U := fun s hs ↦ (hF s hs).contDiffWithinAt
  have hFCont := hFD.continuousOn_deriv_of_isOpen hOpen le_rfl
  have hFI : IntervalIntegrable (deriv F) volume 0 T :=
    (hFCont.mono hSeg).intervalIntegrable_of_Icc hT
  have hDiff : F T - F 0 ≤ ∫ s in (0 : ℝ)..T, curveSpeed w γ s := by
    rw [← intervalIntegral.integral_deriv_eq_sub
      (fun s hs ↦ (hF s (hSeg ((uIcc_of_le hT) ▸ hs))).differentiableAt (by simp)) hFI]
    exact intervalIntegral.integral_mono_on hT hFI
      ((continuous_curveSpeed w hγ).intervalIntegrable _ _) (fun s hs ↦
      (le_abs_self _).trans
        (original_regularized_radial_deriv_le_curveSpeed w hComplete hw h hB hBU hinv hγ
          (hSeg hs) hδ))
  have hF0 : F 0 = δ := by simp [F, h0, Real.sqrt_sq_eq_abs, abs_of_nonneg hδ.le]
  have hFT : Real.sqrt m * ‖B (γ T)‖ ≤ F T := by
    apply (sq_le_sq₀ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) (Real.sqrt_nonneg _)).mp
    rw [mul_pow, Real.sq_sqrt (pointWeight_pos w p).le,
      Real.sq_sqrt (show 0 ≤ δ ^ 2 + m * ‖B (γ T)‖ ^ 2 from by positivity [pointWeight_pos w p])]
    linarith only [sq_nonneg δ]
  linarith only [hDiff, hFT, hF0]

omit [IsManifold 𝓘(ℂ, ℂ) ω M] [T2Space M] in
theorem original_exponential_image_eq_normal_inverse_preimage {p : M} {r : ℝ}
    {W : TopologicalSpace.Opens M} {B : M → ℂ}
    (hEW : MapsTo (exponential w p) (tangentBall w p r) W)
    (hL : LeftInvOn B (exponential w p) (tangentBall w p r))
    (hR : RightInvOn B (exponential w p) W)
    {S : Set ℂ} (hS : S ⊆ tangentBall w p r) :
    exponential w p '' S = (W : Set M) ∩ B ⁻¹' S := by
  ext q
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨hEW (hS hx), by change B (exponential w p x) ∈ S; rwa [hL (hS hx)]⟩
  · intro hq
    exact ⟨B q, hq.2, hR hq.1⟩

/-- An original curve that exits the desired normal ball spends at least the
physical radius before its first exit. -/
theorem original_curveLength_lower_of_exits_normal_ball
    (hComplete : GeodesicallyComplete w) (hw : SmoothWeight M w)
    {p : M} {r a : ℝ} (h : IsNormalRadius w p r) (ha : 0 < a) (har : a < r)
    {γ : ℝ → M} (hγ : IsC1Curve A γ) (hγ₀ : γ 0 = p)
    (hOut : γ 1 ∉ exponential w p '' (tangentBall w p a : Set ℂ)) :
    ENNReal.ofReal a ≤ curveLength w γ := by
  obtain ⟨W, B, hB, hEW, hBW, hL, hR⟩ := exists_original_normal_inverse w h
  let m := pointWeight w p
  let S : Set ℂ := tangentBall w p a
  let K := closedBall (0 : ℂ) (a / Real.sqrt m)
  let V := exponential w p '' S
  let C := exponential w p '' K
  have hS : S ⊆ K := ball_subset_closedBall
  have hK : K ⊆ tangentBall w p r := closedBall_subset_ball
    (div_lt_div_of_pos_right har (Real.sqrt_pos.mpr (pointWeight_pos w p)))
  have h0 : (0 : ℂ) ∈ S := by
    rw [mem_tangentBall_iff_physical_norm, norm_zero, mul_zero]
    exact ha
  have hp : p ∈ V := ⟨0, h0, original_exponential_zero w hComplete p⟩
  have hV : IsOpen V := by
    rw [show V = _ from original_exponential_image_eq_normal_inverse_preimage w hEW hL hR
      (hS.trans hK)]
    exact hB.continuousOn.isOpen_inter_preimage W.isOpen (tangentBall w p a).isOpen
  have hC : IsCompact C := (isCompact_closedBall _ _).image_of_continuousOn
    ((contMDiffOn_original_exponential w h).continuousOn.mono hK)
  let E := Icc (0 : ℝ) 1 ∩ γ ⁻¹' Vᶜ
  have hE : IsCompact E := isCompact_Icc.inter_right (hV.isClosed_compl.preimage hγ.1)
  obtain ⟨T, hExit⟩ := hE.exists_isLeast ⟨1, ⟨zero_le_one, le_rfl⟩, hOut⟩
  have hT₀ : 0 < T := by
    refine lt_of_le_of_ne hExit.1.1.1 ?_
    intro hEq
    have hNo : γ T ∉ V := hExit.1.2
    rw [← hEq, hγ₀] at hNo
    exact hNo hp
  have hT₁ := hExit.1.1.2
  have hBefore (s : ℝ) (hs : 0 ≤ s) (hsT : s < T) : γ s ∈ V := by
    by_contra h
    exact hsT.not_ge (hExit.2 ⟨⟨hs, hsT.le.trans hT₁⟩, h⟩)
  have hLim : γ T ∈ closure V := by
    apply mem_closure_of_tendsto (hγ.1.continuousAt.continuousWithinAt (s := Iio T))
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds hT₀)] with s hs hs₀
    exact hBefore s hs₀.le hs
  have hVC : V ⊆ C := image_mono hS
  have hT_C := closure_minimal hVC hC.isClosed hLim
  have hSeg : MapsTo γ (Icc 0 T) C := by
    intro s hs
    rcases lt_or_eq_of_le hs.2 with hst | rfl
    · exact hVC (hBefore s hs.1 hst)
    · exact hT_C
  have hCW : C ⊆ W := by
    rintro q ⟨x, hx, rfl⟩
    exact hEW (hK hx)
  have hB0 : B (γ 0) = 0 := by
    rw [hγ₀, ← original_exponential_zero w hComplete p, hL (hK (hS h0))]
  have hBLower : a ≤ Real.sqrt m * ‖B (γ T)‖ := by
    by_contra! hLT
    have hIn : B (γ T) ∈ S := (mem_tangentBall_iff_physical_norm w p a _).mpr hLT
    exact hExit.1.2 ⟨B (γ T), hIn, hR (hCW hT_C)⟩
  have hPrefix := original_normal_curveLength_prefix_lower w hComplete hw h hB hBW hR hγ hT₀.le
    (hSeg.mono_right hCW) hB0
  have hScont := continuous_curveSpeed w hγ
  have hNonneg (s : ℝ) : 0 ≤ curveSpeed w γ s := by
    unfold curveSpeed coordinateSpeed
    positivity
  have hInt : (∫ s in (0 : ℝ)..T, curveSpeed w γ s) ≤
      ∫ s in (0 : ℝ)..1, curveSpeed w γ s :=
    intervalIntegral.integral_mono_interval le_rfl hT₀.le hT₁ (ae_of_all _ hNonneg)
      (hScont.intervalIntegrable _ _)
  rw [original_curveLength_eq_intervalIntegral w hγ]
  exact ENNReal.ofReal_le_ofReal (hBLower.trans (hPrefix.trans hInt))

/-- Outside the true image of the smaller normal ball the original intrinsic
distance is at least its physical radius. -/
theorem original_intrinsicEDist_lower_outside_normal_ball
    (hComplete : GeodesicallyComplete w) (hw : SmoothWeight M w)
    {p q : M} {r a : ℝ} (h : IsNormalRadius w p r) (ha : 0 < a) (har : a < r)
    (hOut : q ∉ exponential w p '' (tangentBall w p a : Set ℂ)) :
    ENNReal.ofReal a ≤ intrinsicEDist w p q := by
  simp only [intrinsicEDist, le_iInf_iff]
  intro γ hγ h0 h1
  exact original_curveLength_lower_of_exits_normal_ball w hComplete hw h ha har hγ h0
    (by simpa only [h1] using hOut)

end WP.V5.Geometry.ConformalNormal.MetricConstruction

namespace WP.V5.Geometry.ConformalNormal

open WP.V5.MeasuredGeometry MetricConstruction

/-- The actual original exponential parametrizes the actual open metric
ball whenever the chosen physical radius is below the original normal radius. -/
theorem original_exponential_image_eq_metric_ball
    (X : ProperPointedMeasured) (G : SmoothRealization X)
    (p : X) {r a : ℝ} (h : letI := G.charts; IsNormalRadius G.weight p r)
    (ha : 0 < a) (har : a < r) :
    letI := G.charts
    exponential G.weight p '' (tangentBall G.weight p a : Set ℂ) = ball p a := by
  let _ := G.charts
  let _ := G.analytic
  ext q
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact original_exponential_mem_metric_ball X G p hx
  · intro hq
    by_contra hout
    have hD := original_intrinsicEDist_lower_outside_normal_ball G.weight G.complete_geodesics
      G.smooth h ha har hout
    rw [← G.metric_eq, dist_comm] at hD
    exact ((ENNReal.ofReal_le_ofReal_iff dist_nonneg).mp hD).not_gt (mem_ball.mp hq)

end WP.V5.Geometry.ConformalNormal
