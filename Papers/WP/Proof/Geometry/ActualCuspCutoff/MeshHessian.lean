import Papers.WP.Proof.Geometry.ActualCuspCutoff.MeshRadial
import Papers.WP.Proof.Geometry.ActualCuspCutoff.MeshArrival
/-! Quantitative squared distance variation along a physical ray. -/
noncomputable section
set_option autoImplicit false
open Set Filter Metric MeasureTheory
open scoped ENNReal Topology Manifold ContDiff InnerProductSpace

namespace WP.V5.Spectral.PlanarCutoffs.Mesh
open WP.V5.MeasuredGeometry WP.V5.Geometry.ConformalNormal
open WP.V5.Geometry.ConformalNormal.MetricConstruction

variable {X : ProperPointedMeasured} (g : SmoothRealization X)

open private normal_inverse_point geodesic_contMDiff variation_time_in_normal_chart
  variation_derivative_at_geodesic from Papers.WP.Proof.Local.JointCuspPresmoothing

namespace Rays

variable {g} (L : Rays g)

set_option maxHeartbeats 3000000 in
-- The same two-variable geodesic variation supplies both derivatives in overlapping charts.
theorem distance_variation (x y o : X) {K ε t η : ℝ}
    (hK : 0 < K) (hε : 0 < ε) (hη : 0 < η) (hη' : η ≤ 1)
    (hκ : letI := g.charts; ∀ p : X, |gaussianCurvature g.weight p| ≤ K)
    (hi : letI := g.charts; ENNReal.ofReal ε ≤ globalInjectivityRadius g.weight)
    (hdist : dist (L.path x y t) o < ε)
    (hsmall : K * dist (L.path x y t) o ^ 2 ≤ η / 32) :
    letI := g.charts
    let f (a : ℝ) := dist (L.path x y a) o ^ 2
    DifferentiableAt ℝ f t ∧ DifferentiableAt ℝ (deriv f) t ∧
    |deriv (deriv f) t - 2 * dist x y ^ 2| ≤ η * dist x y ^ 2 ∧
    (t = 0 → deriv f t =
      -(2 * pointWeight g.weight x * ⟪L.tangent x y, L.tangent x o⟫_ℝ)) := by
  let _ := g.charts
  let _ := g.analytic
  let γ := L.path x y
  have hγ : IsGeodesicCurve g.weight γ := (L.initial x y).1
  intro f
  let w := g.weight
  let i := chartIndex g.atlas (γ t)
  let e := g.atlas.chart i
  let E := exponential w o
  let F := e ∘ E
  have hlt := ((ENNReal.ofReal_lt_ofReal_iff hε).mpr hdist).trans_le hi
  obtain ⟨r, hr, hn⟩ := exists_original_normal_radius_gt w o hlt
  obtain ⟨W, B, hB, hEW, _, hBE, _⟩ := exists_original_normal_inverse w hn
  let v := B ∘ γ
  let Z (p : ℝ × ℝ) := F (p.2 • v p.1)
  let V (a : ℝ) := variationTimeDerivative Z (a, 1)
  let J (a : ℝ) := variationTransverseDerivative Z (a, 1)
  have hc : γ t ∈ e.source := chartIndex_mem _ _
  have hnear : ∀ᶠ a in 𝓝 t, γ a ∈ e.source ∧
      v a ∈ (tangentBall w o r : Set ℂ) ∧ E (v a) = γ a ∧
      Real.sqrt (pointWeight w o) * ‖v a‖ = dist (γ a) o := by
    have hD : Continuous (fun a => dist (γ a) o) := hγ.1.dist continuous_const
    filter_upwards [(e.open_source.preimage hγ.1).mem_nhds hc,
      hD.continuousAt (Iio_mem_nhds hr), hD.continuousAt (Iio_mem_nhds hdist)] with a ha h₁ h₂
    exact ⟨ha, normal_inverse_point g hBE h₁
      (((ENNReal.ofReal_lt_ofReal_iff hε).mpr h₂).trans_le hi)⟩
  have hnear' : ∀ᶠ a in 𝓝 t, ContDiffAt ℝ ∞ v a ∧ ContDiffAt ℝ ∞ Z (a, 1) ∧
      V a = fderiv ℝ F (v a) (deriv v a) ∧ J a = fderiv ℝ F (v a) (v a) := by
    filter_upwards [hnear] with a ha
    have haw : γ a ∈ W := ha.2.2.1 ▸ hEW ha.2.1
    have hv : ContDiffAt ℝ ∞ v a :=
      (((hB _ haw).contMDiffAt (W.isOpen.mem_nhds haw)).comp a
        (geodesic_contMDiff g hγ a)).contDiffAt
    have hF : ContDiffAt ℝ ∞ F ((1 : ℝ) • v a) := by
      rw [one_smul]
      exact contDiffAt_original_exponential_chart w hn i ha.2.1 (by
        change E (v a) ∈ e.source
        rw [ha.2.2.1]
        exact ha.1)
    refine ⟨hv, ?_⟩
    simpa only [one_smul] using variation_time_in_normal_chart hF hv
  have ht := hnear.self_of_nhds
  have ht' := hnear'.self_of_nhds
  have hz : (fun a => Z (a, 1)) =ᶠ[𝓝 t] (e ∘ γ) := by
    filter_upwards [hnear] with a ha
    simp only [Z, F, Function.comp_apply, one_smul, ha.2.2.1]
  have hODE := variation_derivative_at_geodesic g hγ i hc hz
    (hnear'.mono fun _ h => h.2.1)
  have hbound : K * (Real.sqrt (pointWeight w o) * ‖v t‖) ^ 2 ≤ η / 32 := by
    rw [ht.2.2.2]
    exact hsmall
  have hec : E (v t) ∈ e.source := by rw [ht.2.2.1]; exact hc
  obtain ⟨d, hd, hD⟩ := radial_estimate g hK hη hη' hκ hn i (v t) (deriv v t)
    ht.2.1 hbound hec
  have he : HasDerivAt (fun s => w.weight i (Z (t, s)) * ‖variationTimeDerivative Z (t, s)‖ ^ 2)
      d 1 := by
    refine hD.congr_of_eventuallyEq ?_
    have hE : ContinuousAt E (v t) :=
      ((contMDiffOn_original_exponential w hn).continuousOn _ ht.2.1).continuousAt
        ((tangentBall w o r).isOpen.mem_nhds ht.2.1)
    have hlim : Tendsto (fun s : ℝ => s • v t) (𝓝 1) (𝓝 (v t)) := by
      have h : Continuous (fun s : ℝ => s • v t) := continuous_id.smul continuous_const
      simpa only [one_smul] using h.tendsto (1 : ℝ)
    filter_upwards [hlim.eventually_mem ((tangentBall w o r).isOpen.mem_nhds ht.2.1),
      (hE.tendsto.comp hlim).eventually_mem (e.open_source.mem_nhds hec)] with s hs₁ hs₂
    have hs : ContDiffAt ℝ ∞ F (s • v t) :=
      contDiffAt_original_exponential_chart w hn i hs₁ hs₂
    have h := variation_time_in_normal_chart (t := t) (s := s) hs ht'.1
    change w.weight i (F (s • v t)) * ‖variationTimeDerivative Z (t, s)‖ ^ 2 = _
    rw [show variationTimeDerivative Z (t, s) = _ from h.2.1]
  have hez : Z (t, 1) = e (γ t) := hz.self_of_nhds
  have hzt : Z (t, 1) ∈ e.target := hez.symm ▸ e.map_source hc
  have hW : DifferentiableAt ℝ (w.weight i) (Z (t, 1)) :=
    ((g.smooth i _ hzt).contDiffAt (e.open_target.mem_nhds hzt)).differentiableAt (by simp)
  have hG := hasDerivAt_gauss_variation_of_energy w i ht'.2.1 hW
    (w.positive i _ hzt) hODE he
  have hF : (fun a => pointWeight w o * ‖v a‖ ^ 2) =ᶠ[𝓝 t] f := by
    filter_upwards [hnear] with a ha
    unfold f
    rw [← ha.2.2.2, mul_pow, Real.sq_sqrt (pointWeight_pos w o).le]
  have hdd : DifferentiableAt ℝ f t :=
    (ht'.1.norm_sq ℝ).differentiableAt (by simp) |>.const_mul (pointWeight w o)
      |>.congr_of_eventuallyEq hF.symm
  have hfirst : deriv f =ᶠ[𝓝 t] fun a =>
      2 * (w.weight i (Z (a, 1)) * ⟪V a, J a⟫_ℝ) := by
    filter_upwards [hnear, hnear', hF.deriv] with a ha ha' hdf
    have hchart : E (v a) ∈ e.source := by rw [ha.2.2.1]; exact ha.1
    have hg := original_exponential_gauss_lemma w g.complete_geodesics g.smooth hn i (deriv v a)
      ha.2.1 hchart
    change w.weight i (F (v a)) *
      ⟪fderiv ℝ F (v a) (v a), fderiv ℝ F (v a) (deriv v a)⟫_ℝ =
      pointWeight w o * ⟪v a, deriv v a⟫_ℝ at hg
    change deriv f a = 2 * (w.weight i (Z (a, 1)) * ⟪V a, J a⟫_ℝ)
    have hv := (ha'.1.differentiableAt (by simp)).hasDerivAt.norm_sq.const_mul (pointWeight w o)
    rw [← hdf, hv.deriv, show Z (a, 1) = F (v a) by simp [Z], ha'.2.2.1,
      ha'.2.2.2, real_inner_comm (fderiv ℝ F (v a) (v a)) (fderiv ℝ F (v a) (deriv v a)), hg]
    ring
  have hdiff : HasDerivAt (deriv f) d t := by
    have hG' := hG.const_mul 2
    rw [show 2 * (d / 2) = d by ring] at hG'
    exact hG'.congr_of_eventuallyEq hfirst
  have hv : V t = fderiv ℝ (e ∘ γ) t 1 := by
    have h := hasDerivAt_variationTime (Z := Z) (ht'.2.1.differentiableAt (by simp))
    rw [← hz.fderiv_eq, h.hasFDerivAt.fderiv, ContinuousLinearMap.toSpanSingleton_apply, one_smul]
  have hJ : J t = -L.tangent (γ t) o := by
    rw [ht'.2.2.2]
    exact L.arrival hlt hn hr ht.2.1 ht.2.2.1
  have hs : w.weight i (F (v t)) * ‖fderiv ℝ F (v t) (deriv v t)‖ ^ 2 = dist x y ^ 2 := by
    rw [← ht'.2.2.1, hv]
    have hf : F (v t) = e (γ t) := by unfold F; rw [Function.comp_apply, ht.2.2.1]
    rw [hf]
    have hspeed : Real.sqrt (w.weight i (e (γ t))) * ‖fderiv ℝ (e ∘ γ) t 1‖ =
        dist x y := L.speed x y t
    rw [← hspeed, mul_pow, Real.sq_sqrt (w.positive i _ (e.map_source hc)).le]
  refine ⟨hdd, hdiff.differentiableAt, ?_, ?_⟩
  · rw [hdiff.deriv, ← hs]
    exact hd
  · intro ht₀
    have h₁ : deriv f t = 2 * (w.weight i (Z (t, 1)) * ⟪V t, J t⟫_ℝ) := hfirst.self_of_nhds
    rw [h₁, hv, hJ, hez]
    subst t
    have h0 : γ 0 = x := L.first x y
    have hv₀ : fderiv ℝ (e ∘ γ) 0 1 = L.tangent x y := by
      unfold e i
      rw [h0]
      exact (L.initial x y).2.2
    rw [hv₀, h0, inner_neg_right]
    have hW₀ : w.weight i (e x) = pointWeight g.weight x := by
      unfold e i
      rw [h0]
      rfl
    rw [hW₀]
    ring

end Rays

end WP.V5.Spectral.PlanarCutoffs.Mesh
