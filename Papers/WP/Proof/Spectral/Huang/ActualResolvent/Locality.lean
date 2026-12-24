import Papers.WP.Proof.Spectral.Huang.ActualDistribution.Cauchy
import Papers.WP.Proof.Spectral.Huang.CauchyCutoff.Uniqueness

/-! Source-local finite jets determine the actual functional on arbitrary
smooth extensions. No cutoff/extension independence result is a field. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency.types false
universe u v w
namespace WP.V5.Spectral.ActualResolvent
open WP WP.External CriticalMeanSource CriticalMeanProof CriticalCountProof
open WP.V5.Task2.CriticalMoving MeasureTheory Set Filter
open scoped _root_.Topology Distributions

theorem actual_extension_eq_of_germ {P : PsiTheory}
    {G : WeilPeterssonGeometry.{u,v} P} {H : HyperbolicCurveGeometry.{u,v,w} G}
    {A : HuangCarrierGeometry G H} {b : HuangBump} (E : ActualWeightedExtension G H A b)
    (n : ℕ) (hn : 1 ≤ n) (phi psi : ℝ → ℝ)
    (hphi : ContDiff ℝ (⊤ : ℕ∞) phi) (hpsi : ContDiff ℝ (⊤ : ℕ∞) psi)
    (heq : ∀ x ∈ Icc 0 (huangMultiplierA b), phi =ᶠ[𝓝 x] psi) :
    E.functional n phi = E.functional n psi := by
  have hj : JetBound (2*E.exponent+2) (huangMultiplierA b) (fun y => phi y-psi y) 0 := by
    refine ⟨le_rfl, ?_⟩
    intro j _hj x hx
    have hz : (fun y => phi y-psi y) =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
      filter_upwards [heq x hx] with y hy
      rw [hy, sub_self]
    rw [hz.iteratedDeriv_eq j]
    simp
  have h := E.continuity n hn phi psi 0 hphi hpsi hj
  have hh : |E.functional n phi-E.functional n psi| ≤ 0 := by simpa only [mul_zero] using h
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hh)

/-- A genuine compact C-infinity cutoff equals one on a NEIGHBORHOOD of
THE WHOLE closed interval, including both original endpoints. -/
theorem exists_interval_test_cutoff (a : ℝ) (ha : 0 ≤ a) :
    ∃ chi : RealTest, ∀ x ∈ Icc 0 a, (chi : ℝ → ℝ) =ᶠ[𝓝 x] (fun _ => 1) := by
  let f : ContDiffBump (0 : ℝ) := ⟨a+1, a+2, by positivity, by linarith⟩
  let chi : RealTest := ⟨f, f.contDiff, f.hasCompactSupport, subset_univ _⟩
  refine ⟨chi, ?_⟩
  intro x hx
  exact f.eventuallyEq_one_of_mem_ball (by
    simp only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]
    rw [abs_of_nonneg hx.1]
    dsimp [f]
    linarith [hx.2])

end WP.V5.Spectral.ActualResolvent
