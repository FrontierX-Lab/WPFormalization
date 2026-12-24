import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Vendor.Uniformization.Complex.RemovableHarmonic
import Papers.WP.Proof.Local.GreenPlanePole

/-! Local Green identities for a harmonic function or a logarithmic pole. -/
noncomputable section
set_option autoImplicit false

open Filter MeasureTheory Set InnerProductSpace Metric
open scoped Topology Laplacian ContDiff

namespace WP.V5.Local.ConformalWitness.AnchoredHull

def euclideanPair (u v : ℂ → ℝ) (z : ℂ) : ℝ :=
  fderiv ℝ u z 1 * fderiv ℝ v z 1 +
  fderiv ℝ u z Complex.I * fderiv ℝ v z Complex.I

private theorem support_mul_integrable {f g : ℂ → ℝ}
    (hf : ∀ z ∈ tsupport g, ContinuousAt f z) (hg : Continuous g)
    (hc : HasCompactSupport g) : Integrable (fun z => f z * g z) := by
  refine Continuous.integrable_of_hasCompactSupport ?_ (hc.mul_left (f := f))
  refine continuous_iff_continuousAt.mpr fun z => ?_
  by_cases hz : z ∈ tsupport g
  · exact (hf z hz).mul hg.continuousAt
  · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hz] with w hw
    simp [hw]

theorem euclideanPair_harmonic (u v : ℂ → ℝ)
    (hu : ∀ z ∈ tsupport v, HarmonicAt u z)
    (hv : ContDiff ℝ 1 v) (hc : HasCompactSupport v) :
    (∫ z, euclideanPair u v z) = 0 := by
  let D (e : ℂ) (f : ℂ → ℝ) (z : ℂ) := fderiv ℝ f z e
  have hD (e : ℂ) (z : ℂ) (hz : z ∈ tsupport v) : ContDiffAt ℝ 1 (D e u) z :=
    ((hu z hz).1.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
  have hi (e : ℂ) : Integrable (fun z => D e u z * D e v z) :=
    support_mul_integrable (fun z hz =>
      (hD e z (tsupport_fderiv_apply_subset ℝ e hz)).continuousAt)
        ((hv.continuous_fderiv (by norm_num)).clm_apply continuous_const) (hc.fderiv_apply ℝ e)
  have hj (e : ℂ) : Integrable (fun z => D e (D e u) z * v z) := by
    refine support_mul_integrable (fun z hz => ?_) hv.continuous hc
    exact ((hD e z hz).fderiv_right (m := 0) (by norm_num)).continuousAt.clm_apply
      continuousAt_const
  have hpart (e : ℂ) : (∫ z, D e u z * D e v z) = -∫ z, D e (D e u) z * v z :=
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (v := e) (f := D e u) (g := v)
      (hj e) (hi e) (support_mul_integrable (fun z hz => (hD e z hz).continuousAt)
        hv.continuous hc) (fun z hz => (hD e z hz).differentiableAt (by norm_num))
          (fun z _ => hv.differentiable (by norm_num) z)
  change (∫ z, D 1 u z * D 1 v z + D Complex.I u z * D Complex.I v z) = 0
  rw [integral_add (hi _) (hi _), hpart, hpart, ← neg_add, ← integral_add (hj _) (hj _)]
  suffices h : (fun z => D 1 (D 1 u) z * v z + D Complex.I (D Complex.I u) z * v z) =
      fun _ => (0 : ℝ) by rw [h, integral_zero, neg_zero]
  funext z
  by_cases hz : z ∈ tsupport v
  · have hd (e : ℂ) : D e (D e u) z = iteratedFDeriv ℝ 2 u z ![e,e] := by
      let A : (ℂ →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ e
      have h := A.hasFDerivAt.comp z
        (((hu z hz).1.fderiv_right (m := 1) (by norm_num)).differentiableAt
          (by norm_num)).hasFDerivAt
      change fderiv ℝ (A ∘ fderiv ℝ u) z e = _
      rw [h.fderiv, ContinuousLinearMap.comp_apply, iteratedFDeriv_two_apply]
      rfl
    have hl : Δ u z = 0 := (hu z hz).2.eq_of_nhds
    rw [laplacian_eq_iteratedFDeriv_complexPlane] at hl
    dsimp only at hl
    rw [← add_mul, hd, hd, hl, zero_mul]
  · simp [image_eq_zero_of_notMem_tsupport hz]


private theorem pair_integrable_off {u v : ℂ → ℝ} {p : ℂ}
    (hu : ∀ z ∈ tsupport v, z ≠ p → HarmonicAt u z)
    (hv : ContDiff ℝ 1 v) (hc : HasCompactSupport v)
    (hp : v =ᶠ[𝓝 p] fun _ => v p) : Integrable (euclideanPair u v) := by
  have hi (e : ℂ) :
      Integrable (fun z => fderiv ℝ u z e * fderiv ℝ v z e) := by
    refine support_mul_integrable (fun z hz => ?_)
      ((hv.continuous_fderiv (by norm_num)).clm_apply continuous_const) (hc.fderiv_apply ℝ e)
    have hne : z ≠ p := by
      rintro rfl
      refine absurd hz ?_
      apply notMem_tsupport_iff_eventuallyEq.mpr
      filter_upwards [hp.eventuallyEq_nhds] with w hw
      simp [hw.fderiv_eq]
    exact (((hu z (tsupport_fderiv_apply_subset ℝ e hz) hne).1.fderiv_right
      (m := 1) (by norm_num)).continuousAt.clm_apply continuousAt_const)
  exact (hi 1).add (hi Complex.I)

private theorem harmonic_fill_pole {p : ℂ} (f : ℂ → ℝ)
    (hu : ∀ᶠ z in 𝓝[≠] p, HarmonicAt f z) (hn : ∃ C, ∀ᶠ z in 𝓝[≠] p, |f z| ≤ C) :
    ∃ g, HarmonicAt g p ∧ ∀ z, z ≠ p → g z = f z := by
  obtain ⟨C, hC⟩ := hn
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhdsWithin_iff.mp (hu.and hC)
  obtain ⟨g, hg, he⟩ := Uniformization.exists_harmonicOnNhd_extension_of_bounded hr
    (u := f) (M := C) (fun _ hz => (hb hz).1) (fun _ hz => (hb hz).2)
  classical
  refine ⟨fun z => if z = p then g z else f z, ?_, fun _ hz => ite_eq_right hz⟩
  refine (harmonicAt_congr_nhds ?_).2 (hg p (mem_ball_self hr))
  filter_upwards [ball_mem_nhds p hr] with z hz
  split
  · rfl
  · exact (he ⟨hz, by assumption⟩).symm

/-- A bounded harmonic remainder contributes no distributional source. -/
theorem euclideanPair_pole (u v : ℂ → ℝ) (p : ℂ)
    (hu : ∀ z ∈ tsupport v, z ≠ p → HarmonicAt u z)
    (hu' : ∀ᶠ z in 𝓝[≠] p, HarmonicAt u z)
    (hn : ∃ C, ∀ᶠ z in 𝓝[≠] p, |u z - (-(2 * Real.pi)⁻¹ * Real.log ‖z - p‖)| ≤ C)
    (hv : ContDiff ℝ 1 v) (hc : HasCompactSupport v)
    (hp : v =ᶠ[𝓝 p] fun _ => v p) : (∫ z, euclideanPair u v z) = v p := by
  let L := fun z : ℂ => -(2 * Real.pi)⁻¹ * Real.log ‖z - p‖
  have hL (z : ℂ) (hz : z ≠ p) : HarmonicAt L z := by
    have ha : AnalyticAt ℂ (fun w => w - p) z := analyticAt_id.sub analyticAt_const
    exact (ha.harmonicAt_log_norm (sub_ne_zero.mpr hz)).const_smul
  have hR : ∀ᶠ z in 𝓝[≠] p, HarmonicAt (u - L) z := by
    filter_upwards [hu', self_mem_nhdsWithin] with z hz h
    exact hz.sub (hL z h)
  obtain ⟨g, hg, he⟩ := harmonic_fill_pole (u - L) hR hn
  have he' (z : ℂ) (hz : z ≠ p) : g =ᶠ[𝓝 z] u - L := by
    filter_upwards [isOpen_ne.mem_nhds hz] with w hw
    exact he _ hw
  have hgh (z : ℂ) (hz : z ∈ tsupport v) : HarmonicAt g z := by
    by_cases h : z = p
    · exact h.symm ▸ hg
    · exact (harmonicAt_congr_nhds (he' z h)).2 ((hu z hz h).sub (hL z h))
  have heq : euclideanPair g v = fun z => euclideanPair u v z - euclideanPair L v z := by
    funext z
    by_cases hz : z ∈ tsupport v
    · by_cases h : z = p
      · subst z
        simp [euclideanPair, hp.fderiv_eq]
      · have hd := ((hu z hz h).1.differentiableAt (by norm_num)).hasFDerivAt.sub
          ((hL z h).1.differentiableAt (by norm_num)).hasFDerivAt
        simp only [euclideanPair, (he' z h).fderiv_eq, hd.fderiv, sub_apply]
        ring
    · simp [euclideanPair, (notMem_tsupport_iff_eventuallyEq.mp hz).fderiv_eq]
  have h := euclideanPair_harmonic g v hgh hv hc
  rw [heq, integral_sub (pair_integrable_off hu hv hc hp)
    (pair_integrable_off (fun z _ => hL z) hv hc hp)] at h
  exact (sub_eq_zero.mp h).trans (greenPlanePole_integral_all p v hv hc)

end WP.V5.Local.ConformalWitness.AnchoredHull
