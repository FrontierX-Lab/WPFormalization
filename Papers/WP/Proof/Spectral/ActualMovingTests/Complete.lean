import Papers.WP.Proof.Spectral.ActualMovingTests.ActualChebyshev
import Papers.WP.Proof.Spectral.ActualMovingTests.FullRegime
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace WP.V5.Spectral.ActualMovingTests
open Set Filter Asymptotics Real
open WP.V5.Task2.CriticalMoving WP.V5.Spectral.CriticalMeanProof
open scoped _root_.Topology

/-- Complete original K.2 scalar source consumer. C depends only on the SAME
fixed multiplier, phi, K,m; it is chosen BEFORE c,Q, the cusp sequence, sigma,
and all Huang constants/thresholds. eta(g)->0 gives the LITERAL subpower factor.
No trace/operator/surface limit is asserted here. -/
lemma actual_edge_chebyshev_complete (b : HuangMultiplier) (φ : ℝ → ℝ)
    (hφ : ContDiffOn ℝ (⊤:ℕ∞) φ (Ici 0))
    (hgap : ∃ a : ℝ, 0<a ∧ ∀ t : ℝ, 0≤t → t<a → φ t=0)
    (htail : HasCompactSupport φ ∨ ∃ T V : ℝ, ∀ t : ℝ, T≤t → φ t=V) (K m : ℕ) :
    ∃ C : ℝ, 0<C ∧
      (∀ c ∈ Ioc (0:ℝ) 1, ∀ Q : ℕ, 1≤Q →
        compactDerivativeNorm b.endpoint m
          (fun x => (actualChebyshevR b φ c Q).eval x-lawfulXi b φ c x)≤
            C*(Q:ℝ)^(-(K:ℤ))*c^(-(2*(K+2*m+2):ℕ):ℤ)) ∧
      ∀ n : ℕ → ℕ,
        Tendsto (fun g => cuspScale g (n g)) atTop (𝓝 0) →
        (∀ᶠ g : ℕ in atTop, 0<cuspScale g (n g)) →
        ((fun g : ℕ => log (1/cuspScale g (n g))) =o[atTop] (fun g => log (g:ℝ))) →
        ∀ D₀ D₃ : ℕ, 1≤D₀ → 1≤D₃ → ∀ σ : ℝ, 0<σ →
        σ < min ((2*(D₃:ℝ))⁻¹) (min ((6*(D₀:ℝ))⁻¹) (1/4)) →
        Tendsto (huangPowerDegree σ) atTop atTop ∧
        Tendsto (fun g : ℕ => (n g+1:ℝ)^2/(g:ℝ)) atTop (𝓝 0) ∧
        Tendsto (fun g : ℕ => (huangPowerDegree σ g:ℝ)^D₃*(n g+1:ℝ)/(g:ℝ)) atTop (𝓝 0) ∧
        ∀ Cadd : ℝ, 2≤Cadd → ∀ n₀ g₀ : ℕ,
        ∃ eta : ℕ → ℝ, Tendsto eta atTop (𝓝 0) ∧ ∃ N : ℕ, ∀ g : ℕ, N≤g →
          max 3 g₀≤g ∧ max 1 n₀≤n g ∧ cuspScale g (n g)∈Ioc (0:ℝ) 1 ∧
          1≤huangPowerDegree σ g ∧
          Cadd*(n g+1:ℝ)^2+Cadd*(huangPowerDegree σ g:ℝ)^D₃*(n g+1:ℝ)≤(g:ℝ) ∧
          compactDerivativeNorm b.endpoint m
            (fun x => (actualChebyshevR b φ (cuspScale g (n g)) (huangPowerDegree σ g)).eval x-
              lawfulXi b φ (cuspScale g (n g)) x)≤
                C*(huangPowerDegree σ g:ℝ)^(-(K:ℤ))*(cuspScale g (n g))^(-(2*(K+2*m+2):ℕ):ℤ) ∧
          C*(cuspScale g (n g))^(-(2*(K+2*m+2):ℕ):ℤ)=(g:ℝ)^(eta g) ∧
          compactDerivativeNorm b.endpoint m
            (fun x => (actualChebyshevR b φ (cuspScale g (n g)) (huangPowerDegree σ g)).eval x-
              lawfulXi b φ (cuspScale g (n g)) x)≤
                (huangPowerDegree σ g:ℝ)^(-(K:ℤ))*(g:ℝ)^(eta g) := by
  obtain ⟨C,hC,hbound⟩ := actual_chebyshev_bound b φ hφ hgap htail K m
  refine ⟨C,hC,hbound,?_⟩
  intro n hc hpos hlog D₀ D₃ hD₀ hD₃ σ hσ hσrange
  have hsmall := (original_sigma_budgets D₀ D₃ hD₀ hD₃ σ hσrange).1
  refine ⟨huangPowerDegree_tendsto σ hσ,moving_square_threshold n hc,
    moving_degree_threshold n σ D₃ hc hsmall,?_⟩
  intro Cadd hCadd n₀ g₀
  obtain ⟨eta,heta,heq⟩ := inverse_scale_power_subpower
    (fun g => cuspScale g (n g)) hpos hlog C hC (2*(K+2*m+2))
  refine ⟨eta,heta,?_⟩
  have hc1 : ∀ᶠ g : ℕ in atTop, cuspScale g (n g)≤1 :=
    (hc.eventually (eventually_lt_nhds (by norm_num : (0:ℝ)<1))).mono fun _ h => h.le
  have hwhole : ∀ᶠ g : ℕ in atTop,
      max 3 g₀≤g ∧ max 1 n₀≤n g ∧ cuspScale g (n g)∈Ioc (0:ℝ) 1 ∧
      1≤huangPowerDegree σ g ∧
      Cadd*(n g+1:ℝ)^2+Cadd*(huangPowerDegree σ g:ℝ)^D₃*(n g+1:ℝ)≤(g:ℝ) ∧
      compactDerivativeNorm b.endpoint m
        (fun x => (actualChebyshevR b φ (cuspScale g (n g)) (huangPowerDegree σ g)).eval x-
          lawfulXi b φ (cuspScale g (n g)) x)≤
            C*(huangPowerDegree σ g:ℝ)^(-(K:ℤ))*(cuspScale g (n g))^(-(2*(K+2*m+2):ℕ):ℤ) ∧
      C*(cuspScale g (n g))^(-(2*(K+2*m+2):ℕ):ℤ)=(g:ℝ)^(eta g) ∧
      compactDerivativeNorm b.endpoint m
        (fun x => (actualChebyshevR b φ (cuspScale g (n g)) (huangPowerDegree σ g)).eval x-
          lawfulXi b φ (cuspScale g (n g)) x)≤
            (huangPowerDegree σ g:ℝ)^(-(K:ℤ))*(g:ℝ)^(eta g) := by
    filter_upwards [original_huang_domain_eventually n σ hσ D₃ hsmall hc hpos hlog Cadd n₀ g₀,
      hpos,hc1,heq] with g hg hp hle he
    have hcg : cuspScale g (n g)∈Ioc (0:ℝ) 1 := ⟨hp,hle⟩
    have hb := hbound (cuspScale g (n g)) hcg (huangPowerDegree σ g) hg.2.2.1
    refine ⟨hg.1,hg.2.1,hcg,hg.2.2.1,hg.2.2.2,hb,he,?_⟩
    calc
      _ ≤ C*(huangPowerDegree σ g:ℝ)^(-(K:ℤ))*(cuspScale g (n g))^(-(2*(K+2*m+2):ℕ):ℤ) := hb
      _ = (huangPowerDegree σ g:ℝ)^(-(K:ℤ))*(g:ℝ)^(eta g) := by rw [← he];ring
  exact eventually_atTop.mp hwhole

#print axioms actual_edge_chebyshev_complete
end WP.V5.Spectral.ActualMovingTests
