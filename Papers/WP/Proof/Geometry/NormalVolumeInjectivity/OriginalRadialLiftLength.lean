import Papers.WP.Proof.Geometry.NormalVolumeInjectivity.BoundedPathLift
import Papers.WP.Proof.Geometry.ConformalMetricConstruction.NormalCoordinates.NormalMetricBall
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! Radial confinement for lifts through the original local exponential map. -/

noncomputable section
set_option autoImplicit false
open Filter Function InnerProductSpace MeasureTheory Metric Set
open scoped ContDiff ENNReal InnerProductSpace Manifold Topology

namespace WP.V5.Geometry.ConformalNormal.MetricConstruction

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) ω M]
  {A : CountableAtlas M} (w : AtlasWeight M A)

private theorem regularized_radial_lift_derivative {γ : ℝ → M} (hγ : IsC1Curve A γ)
    {p : M} {β : ℝ → ℂ} {t : ℝ}
    (hβ : ContinuousAt β t) (hEq : exponential w p ∘ β =ᶠ[𝓝 t] γ)
    (i : ℕ) (hi : γ t ∈ (A.chart i).source) {L : ℂ ≃L[ℝ] ℂ}
    (hL : HasStrictFDerivAt ((A.chart i) ∘ exponential w p)
      (L : ℂ →L[ℝ] ℂ) (β t))
    (hGauss : ∀ u : ℂ, w.weight i ((A.chart i) (γ t)) * ⟪L (β t), L u⟫_ℝ =
      pointWeight w p * ⟪β t, u⟫_ℝ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ d ≤ curveSpeed w γ t, HasDerivAt
      (fun s ↦ Real.sqrt (δ ^ 2 + pointWeight w p * ‖β s‖ ^ 2)) d t := by
  let e := A.chart i
  let F := e ∘ exponential w p
  let G := e ∘ γ
  let v := fderiv ℝ G t 1
  let m := pointWeight w p
  let n := w.weight i (e (γ t))
  let x := β t
  let u := L.symm v
  let B := hL.localInverse F L x
  have hm : 0 < m := pointWeight_pos w p
  have hn : 0 < n := w.positive i _ (e.map_source hi)
  have hF0 : F x = G t := congrArg e hEq.self_of_nhds
  have hG : DifferentiableAt ℝ G t :=
    ((hγ.2 i).contDiffAt ((e.open_source.preimage hγ.1).mem_nhds hi)).differentiableAt (by simp)
  have hInv : HasFDerivAt B (L.symm : ℂ →L[ℝ] ℂ) (G t) := by
    rw [← hF0]
    exact hL.to_localInverse.hasFDerivAt
  have hSame : β =ᶠ[𝓝 t] B ∘ G := by
    filter_upwards [hβ.tendsto.eventually hL.eventually_left_inverse, hEq] with s hs he
    change B (F (β s)) = β s at hs
    change exponential w p (β s) = γ s at he
    change β s = B (e (γ s))
    rw [← he]
    exact hs.symm
  have hβD : HasDerivAt β u t :=
    ((hInv.comp t hG.hasFDerivAt).hasDerivAt).congr_of_eventuallyEq hSame
  let H (s : ℝ) := δ ^ 2 + m * ‖β s‖ ^ 2
  have hPos : 0 < H t := by dsimp [H]; positivity
  have hHD : HasDerivAt H (m * (2 * ⟪x, u⟫_ℝ)) t :=
    (hβD.norm_sq.const_mul m).const_add _
  have hd : HasDerivAt (fun s ↦ Real.sqrt (H s)) (m * ⟪x, u⟫_ℝ / Real.sqrt (H t)) t := by
    convert hHD.sqrt hPos.ne' using 1
    ring
  refine ⟨_, ?_, hd⟩
  have hP : n * ⟪L x, v⟫_ℝ = m * ⟪x, u⟫_ℝ := by
    have H := hGauss u
    change n * ⟪L x, L (L.symm v)⟫_ℝ = m * ⟪x, u⟫_ℝ at H
    rwa [L.apply_symm_apply] at H
  have hSelf : n * ‖L x‖ ^ 2 = m * ‖x‖ ^ 2 := by
    have hG := hGauss x
    change n * ⟪L x, L x⟫_ℝ = m * ⟪x, x⟫_ℝ at hG
    simpa only [real_inner_self_eq_norm_sq] using hG
  have hRad : Real.sqrt n * ‖L x‖ = Real.sqrt m * ‖x‖ := by
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rwa [mul_pow, mul_pow, Real.sq_sqrt hn.le, Real.sq_sqrt hm.le]
  have hSpeed : curveSpeed w γ t = Real.sqrt n * ‖v‖ := curveSpeed_eq_in_chart w hγ hi
  have hB : Real.sqrt m * ‖x‖ ≤ Real.sqrt (H t) := by
    apply (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
    rw [mul_pow, Real.sq_sqrt hm.le, Real.sq_sqrt hPos.le]
    change m * ‖x‖ ^ 2 ≤ δ ^ 2 + m * ‖x‖ ^ 2
    linarith only [sq_nonneg δ]
  rw [← hP, div_le_iff₀ (Real.sqrt_pos.mpr hPos)]
  calc
    n * ⟪L x, v⟫_ℝ ≤ n * (‖L x‖ * ‖v‖) :=
      mul_le_mul_of_nonneg_left ((le_abs_self _).trans (abs_real_inner_le_norm _ _)) hn.le
    _ = (Real.sqrt n * ‖L x‖) * (Real.sqrt n * ‖v‖) := by
      calc
        n * (‖L x‖ * ‖v‖) = (Real.sqrt n) ^ 2 * (‖L x‖ * ‖v‖) := by
          rw [Real.sq_sqrt hn.le]
        _ = _ := by ring
    _ = (Real.sqrt m * ‖x‖) * curveSpeed w γ t := by rw [hRad, ← hSpeed]
    _ ≤ Real.sqrt (H t) * curveSpeed w γ t :=
      mul_le_mul_of_nonneg_right hB (by rw [hSpeed]; positivity)
    _ = _ := mul_comm _ _

/-- For any actual lifted original path, the radial norm can increase by
at most its original physical length. -/
theorem original_radial_norm_le_of_lift_prefix {p : M} {r : ℝ}
    (hD : ∀ x ∈ ball (0 : ℂ) r,
      let i := chartIndex A (exponential w p x)
      ∃ L : ℂ ≃L[ℝ] ℂ, HasStrictFDerivAt
        ((A.chart i) ∘ exponential w p) (L : ℂ →L[ℝ] ℂ) x)
    (hGauss : ∀ i x, x ∈ ball (0 : ℂ) r →
      exponential w p x ∈ (A.chart i).source →
      let F := (A.chart i) ∘ exponential w p
      let L := fderiv ℝ F x
      ∀ a : ℂ, w.weight i (F x) * ⟪L x, L a⟫_ℝ = pointWeight w p * ⟪x, a⟫_ℝ)
    {γ : ℝ → M} (hγ : IsC1Curve A γ) {T : ℝ} (hT : 0 ≤ T)
    {β : ℝ → ℂ} (hβ : ContinuousOn β (Icc 0 T))
    (hLU : MapsTo β (Icc 0 T) (ball (0 : ℂ) r))
    (hE : EqOn (exponential w p ∘ β) γ (Icc 0 T)) :
    Real.sqrt (pointWeight w p) * ‖β T‖ ≤ Real.sqrt (pointWeight w p) * ‖β 0‖ +
      ∫ s in (0 : ℝ)..T, curveSpeed w γ s := by
  let m := pointWeight w p
  have hm : 0 < m := pointWeight_pos w p
  let speed := curveSpeed w γ
  let I (t : ℝ) := ∫ s in (0 : ℝ)..t, speed s
  have hSpeed := continuous_curveSpeed w hγ
  have hID (t : ℝ) : HasDerivAt I (speed t) t :=
    intervalIntegral.integral_hasDerivAt_right (hSpeed.intervalIntegrable _ _)
      hSpeed.aestronglyMeasurable.stronglyMeasurableAtFilter hSpeed.continuousAt
  have hIC : Continuous I := continuous_iff_continuousAt.mpr fun t ↦ (hID t).continuousAt
  apply le_of_forall_pos_le_add
  intro δ hδ
  let F (t : ℝ) := Real.sqrt (δ ^ 2 + m * ‖β t‖ ^ 2)
  let H := I - F
  have hFcont : ContinuousOn F (Icc 0 T) :=
    Real.continuous_sqrt.comp_continuousOn' (continuousOn_const.add
      (continuousOn_const.mul (hβ.norm.pow 2)))
  have hHD (t : ℝ) (ht : t ∈ interior (Icc 0 T)) :
      ∃ d : ℝ, 0 ≤ d ∧ HasDerivAt H d t := by
    have hj : t ∈ Icc 0 T := interior_subset ht
    have hn : Icc 0 T ∈ 𝓝 t := mem_interior_iff_mem_nhds.mp ht
    let i := chartIndex A (γ t)
    let e := A.chart i
    have hi : γ t ∈ e.source := chartIndex_mem A _
    have hEq : exponential w p ∘ β =ᶠ[𝓝 t] γ := hE.eventuallyEq_of_mem hn
    have hEt : exponential w p (β t) = γ t := hEq.self_of_nhds
    have hi' : exponential w p (β t) ∈ e.source := hEt.symm ▸ hi
    obtain ⟨L, hL₀⟩ := hD (β t) (hLU hj)
    have hL : HasStrictFDerivAt (e ∘ exponential w p) (L : ℂ →L[ℝ] ℂ) (β t) := by
      have hiEq : chartIndex A (exponential w p (β t)) = i := congrArg (chartIndex A) hEt
      rwa [hiEq] at hL₀
    have hG := hGauss i (β t) (hLU hj) hi'
    have hFL : fderiv ℝ (e ∘ exponential w p) (β t) = L.toContinuousLinearMap :=
      hL.hasFDerivAt.fderiv
    have hG' : ∀ a : ℂ, w.weight i (e (γ t)) * ⟪L (β t), L a⟫_ℝ = m * ⟪β t, a⟫_ℝ := by
      change ∀ a : ℂ, w.weight i (e (exponential w p (β t))) *
        ⟪fderiv ℝ (e ∘ exponential w p) (β t) (β t),
          fderiv ℝ (e ∘ exponential w p) (β t) a⟫_ℝ = m * ⟪β t, a⟫_ℝ at hG
      rwa [hEt, hFL] at hG
    obtain ⟨d, hd, hFD⟩ := regularized_radial_lift_derivative w hγ (hβ.continuousAt hn)
      hEq i hi hL hG' hδ
    exact ⟨speed t - d, sub_nonneg.mpr hd, (hID t).sub hFD⟩
  have hMono : MonotoneOn H (Icc 0 T) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 T) (hIC.continuousOn.sub hFcont)
    · exact fun t ht ↦ (hHD t ht).choose_spec.2.differentiableAt.differentiableWithinAt
    · intro t ht
      obtain ⟨d, hd, hDer⟩ := hHD t ht
      rwa [hDer.deriv]
  have hBound := hMono (show 0 ∈ Icc 0 T from ⟨le_rfl, hT⟩)
    (show T ∈ Icc 0 T from ⟨hT, le_rfl⟩) hT
  change I 0 - F 0 ≤ I T - F T at hBound
  have hI0 : I 0 = 0 := intervalIntegral.integral_same
  have hFT : Real.sqrt m * ‖β T‖ ≤ F T := by
    apply (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
    rw [mul_pow, Real.sq_sqrt hm.le, Real.sq_sqrt (show 0 ≤ δ ^ 2 + m * ‖β T‖ ^ 2 by positivity)]
    linarith only [sq_nonneg δ]
  have hF0 : F 0 ≤ Real.sqrt m * ‖β 0‖ + δ := by
    have hN : 0 ≤ Real.sqrt m * ‖β 0‖ := by positivity
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (add_nonneg hN hδ.le)).mp
    change Real.sqrt (δ ^ 2 + m * ‖β 0‖ ^ 2) ^ 2 ≤ _
    rw [Real.sq_sqrt (by positivity)]
    have hSq : (Real.sqrt m * ‖β 0‖) ^ 2 = m * ‖β 0‖ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hm.le]
    rw [← hSq]
    nlinarith only [mul_nonneg hN hδ.le]
  change Real.sqrt m * ‖β T‖ ≤ Real.sqrt m * ‖β 0‖ + I T + δ
  linarith only [hBound, hI0, hFT, hF0]

end WP.V5.Geometry.ConformalNormal.MetricConstruction
