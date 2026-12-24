import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Meromorphic.FactorizedRational
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Tactic

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace WP.Analysis
open Complex Metric Filter Function
open scoped Topology

/-- The logarithmic derivative of an actual finite product of linear factors. -/
theorem logDeriv_factorizedRational {d : ℂ → ℤ} (hd : d.HasFiniteSupport)
    {z : ℂ} (hz : ∀ u ∈ hd.toFinset, z ≠ u) :
    logDeriv (∏ᶠ u, (· - u) ^ d u) z =
      ∑ u ∈ hd.toFinset, (d u : ℂ) * (z - u)⁻¹ := by
  rw [finprod_eq_prod_of_mulSupport_subset (s := hd.toFinset) _
    (by simp [Function.FactorizedRational.mulSupport])]
  rw [logDeriv_prod]
  · apply Finset.sum_congr rfl
    intro u hu
    change logDeriv (fun z => (z - u) ^ d u) z = _
    rw [logDeriv_fun_zpow (f := fun z : ℂ => z - u) (by fun_prop)]
    simp [logDeriv_apply]
  · intro u hu
    exact zpow_ne_zero _ (sub_ne_zero.mpr (hz u hu))
  · intro u hu
    exact ((differentiableAt_id.sub_const u).zpow (Or.inl (sub_ne_zero.mpr (hz u hu))))

/-- A finite divisor supported inside a circle has its expected logarithmic integral. -/
theorem circleIntegral_logDeriv_factorizedRational {d : ℂ → ℤ}
    (hd : d.HasFiniteSupport) (c : ℂ) (R : ℝ) (hR : 0 ≤ R)
    (hs : ∀ u ∈ hd.toFinset, u ∈ Metric.ball c R) :
    circleIntegral (logDeriv (∏ᶠ u, (· - u) ^ d u)) c R =
      (2 * Real.pi * Complex.I) * (∑ u ∈ hd.toFinset, (d u : ℂ)) := by
  have hne : ∀ z ∈ Metric.sphere c R, ∀ u ∈ hd.toFinset, z ≠ u := by
    intro z hz u hu hzu
    subst z
    have := hs u hu
    exact (not_lt_of_ge (Metric.mem_sphere.mp hz).ge) (Metric.mem_ball.mp this)
  have hi : ∀ u ∈ hd.toFinset,
      CircleIntegrable (fun z : ℂ => (d u : ℂ) * (z - u)⁻¹) c R := by
    intro u hu
    apply ContinuousOn.circleIntegrable hR
    exact continuousOn_const.mul
      ((continuous_id.sub continuous_const).continuousOn.inv₀
        (fun z hz => sub_ne_zero.mpr (hne z hz u hu)))
  calc
    _ = circleIntegral (fun z => ∑ u ∈ hd.toFinset, (d u : ℂ) * (z - u)⁻¹) c R :=
      circleIntegral.integral_congr hR fun z hz => logDeriv_factorizedRational hd (hne z hz)
    _ = ∑ u ∈ hd.toFinset, circleIntegral (fun z => (d u : ℂ) * (z - u)⁻¹) c R :=
      circleIntegral.integral_fun_sum hi
    _ = ∑ u ∈ hd.toFinset, (d u : ℂ) * (2 * Real.pi * Complex.I) := by
      apply Finset.sum_congr rfl
      intro u hu
      rw [circleIntegral.integral_const_mul, circleIntegral.integral_sub_inv_of_mem_ball (hs u hu)]
    _ = _ := by rw [← Finset.sum_mul]; ring

/-- The argument principle on a disk with nonvanishing boundary. The function
is analytic near the closed disk, and the divisor counts actual zero multiplicities. -/
theorem circleIntegral_logDeriv_eq_divisor_sum_on (f : ℂ → ℂ)
    (R : ℝ) (hR : 0 < R) (ha : AnalyticOnNhd ℂ f (Metric.closedBall 0 R))
    (hb : ∀ z ∈ Metric.sphere (0 : ℂ) R, f z ≠ 0) :
    circleIntegral (logDeriv f) 0 R =
      (2 * Real.pi * Complex.I) * (∑ᶠ z, MeromorphicOn.divisor f (Metric.closedBall 0 R) z : ℤ) := by
  classical
  let U := Metric.closedBall (0 : ℂ) R
  let d := MeromorphicOn.divisor f U
  have hRs : (R : ℂ) ∈ Metric.sphere (0 : ℂ) R := by
    simp [Complex.norm_real, abs_of_pos hR]
  have hRc : (R : ℂ) ∈ U := Metric.sphere_subset_closedBall hRs
  have horderR : meromorphicOrderAt f (R : ℂ) = 0 :=
    (ha _ hRc).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr (hb _ hRs)
  have horder : ∀ u : U, meromorphicOrderAt f u ≠ ⊤ := by
    intro u
    exact ha.meromorphicOn.meromorphicOrderAt_ne_top_of_isPreconnected
      (convex_closedBall (0 : ℂ) R).isPreconnected hRc u.property
      (by rw [horderR]; simp)
  have hd : d.support.Finite := d.finiteSupport (isCompact_closedBall 0 R)
  have hdz : ∀ z ∈ Metric.sphere (0 : ℂ) R, d z = 0 := by
    intro z hz
    dsimp [d]
    rw [ha.meromorphicOn.divisor_apply (Metric.sphere_subset_closedBall hz),
      (ha z (Metric.sphere_subset_closedBall hz)).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr
        (hb z hz)]
    simp
  have hs : ∀ u ∈ hd.toFinset, u ∈ Metric.ball (0 : ℂ) R := by
    intro u hu
    have hu' : u ∈ d.support := hd.mem_toFinset.mp hu
    have huc : u ∈ U := d.supportWithinDomain hu'
    have hle : ‖u‖ ≤ R := mem_closedBall_zero_iff.mp huc
    apply mem_ball_zero_iff.mpr
    apply lt_of_le_of_ne hle
    intro he
    exact hu' (hdz u (by simpa [Metric.mem_sphere] using he))
  obtain ⟨g, hga, hgn, heq⟩ := ha.meromorphicOn.extract_zeros_poles horder hd
  let φ : ℂ → ℂ := ∏ᶠ u, (· - u) ^ d u
  have hφa : ∀ z, AnalyticAt ℂ φ z :=
    fun z => Function.FactorizedRational.analyticAt (MeromorphicOn.AnalyticOnNhd.divisor_nonneg ha z)
  have hφn : ∀ z ∈ Metric.sphere (0 : ℂ) R, φ z ≠ 0 :=
    fun z hz => Function.FactorizedRational.ne_zero (hdz z hz)
  have hperfect : Preperfect U := by
    dsimp [U]
    rw [← closure_ball (0 : ℂ) hR.ne']
    exact isOpen_ball.perfect_closure.2
  have hld : Set.EqOn (logDeriv f) (fun z => logDeriv φ z + logDeriv g z)
      (Metric.sphere (0 : ℂ) R) := by
    intro z hz
    have hzc : z ∈ U := Metric.sphere_subset_closedBall hz
    have hprod : AnalyticAt ℂ (φ * g) z := (hφa z).mul (hga z hzc)
    have heq' : f =ᶠ[𝓝[≠] z] φ * g :=
      (ha z hzc).meromorphicAt.eventuallyEq_nhdsNE_of_eventuallyEq_codiscreteWithin_preperfect
        hprod.meromorphicAt hzc hperfect heq
    have heq'' : f =ᶠ[𝓝 z] φ * g :=
      ((ha z hzc).continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE hprod.continuousAt).mp heq'
    rw [(logDeriv_congr_nhds heq'').eq_of_nhds]
    exact logDeriv_mul z (hφn z hz) (hgn ⟨z, hzc⟩)
      (hφa z).differentiableAt (hga z hzc).differentiableAt
  have hgld : AnalyticOnNhd ℂ (logDeriv g) U := by
    intro z hz
    exact (hga z hz).deriv.div (hga z hz) (hgn ⟨z, hz⟩)
  have hg0 : circleIntegral (logDeriv g) 0 R = 0 := by
    exact (hgld.differentiableOn.mono Metric.closure_ball_subset_closedBall).diffContOnCl.circleIntegral_eq_zero hR.le
  have hφld : ContinuousOn (logDeriv φ) (Metric.sphere (0 : ℂ) R) := by
    intro z hz
    exact ((hφa z).deriv.continuousAt.div (hφa z).continuousAt (hφn z hz)).continuousWithinAt
  calc
    _ = circleIntegral (fun z => logDeriv φ z + logDeriv g z) 0 R :=
      circleIntegral.integral_congr hR.le hld
    _ = circleIntegral (logDeriv φ) 0 R + circleIntegral (logDeriv g) 0 R :=
      circleIntegral.integral_add (hφld.circleIntegrable hR.le)
        ((hgld.continuousOn.mono Metric.sphere_subset_closedBall).circleIntegrable hR.le)
    _ = (2 * Real.pi * Complex.I) * (∑ u ∈ hd.toFinset, (d u : ℂ)) := by
      rw [hg0, add_zero]
      exact circleIntegral_logDeriv_factorizedRational hd 0 R hR.le hs
    _ = _ := by rw [finsum_eq_sum _ hd]; push_cast; rfl

/-- The argument principle for an entire function with nonvanishing boundary. -/
theorem circleIntegral_logDeriv_eq_divisor_sum (f : ℂ → ℂ)
    (hf : Differentiable ℂ f) (R : ℝ) (hR : 0 < R)
    (hb : ∀ z ∈ Metric.sphere (0 : ℂ) R, f z ≠ 0) :
    circleIntegral (logDeriv f) 0 R =
      (2 * Real.pi * Complex.I) * (∑ᶠ z, MeromorphicOn.divisor f (Metric.closedBall 0 R) z : ℤ) :=
  circleIntegral_logDeriv_eq_divisor_sum_on f R hR (fun z _ => hf.analyticAt z) hb

end WP.Analysis
