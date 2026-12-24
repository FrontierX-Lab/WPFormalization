import Papers.WP.Proof.Spectral.Huang.Critical.CriticalMonomialBounds
import Papers.WP.Proof.Spectral.Huang.Detector.HuangPolynomialData

noncomputable section
set_option autoImplicit false
universe u v w
namespace WP.V5.Spectral.CriticalMeanProof
open WP.External Real Filter
open scoped Topology

/-- The actual degree-one orbital hypothesis needed by Huang's common
truncation first-moment bound. It follows on the critical envelope from q=2,
without a degree-dependent or quadratic-in-cusps genus threshold. -/
theorem critical_actual_base_orbital_bound {P : WP.PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (H : HyperbolicCurveGeometry.{u,v,w} G)
    (A : HuangCarrierGeometry.{u,v,w} G H) (b : HuangBump)
    (d : HuangPolynomialData G H A b) (M : ℝ) (hM : 0 < M) :
    ∀ᶠ g : ℕ in atTop, ∀ n : ℕ, (n + 1 : ℝ) ≤ M * sqrt g →
      huangOrbitalRemainder G H (huangCanonicalCoefficients G H A) g n 0
        (huangConvolutionTest b 1) d.length ≤ (g : ℝ) := by
  obtain ⟨θ, hθ, D, _hD, hmono⟩ := critical_actual_monomial_error G H A b M d.length d.bound
    hM d.length_ge_one d.bound_nonneg d.convolution_tests
  have hs := (tendsto_natCast_atTop_atTop :
    Tendsto (fun g : ℕ => (g : ℝ)) atTop atTop).eventually
    ((tendsto_rpow_atTop hθ).eventually (eventually_ge_atTop ((d.length + 2) * 2)))
  have hl := (tendsto_natCast_atTop_atTop :
    Tendsto (fun g : ℕ => (g : ℝ)) atTop atTop).eventually
    (eventually_ge_atTop (M ^ 2 * (((D * 2 : ℕ) : ℝ) ^ (D * 2))))
  filter_upwards [hmono, hs, hl, eventually_ge_atTop 1] with g hmg hsg hlg hg
  intro n hn
  have hg0 : (0 : ℝ) < g := by exact_mod_cast (show 0 < g by omega)
  have hsq : (n + 1 : ℝ) ^ 2 ≤ M ^ 2 * g := by
    have hh : (n + 1 : ℝ) ^ 2 ≤ (M * sqrt g) ^ 2 := by gcongr
    nlinarith [sq_sqrt hg0.le]
  have hscale : (n + 1 : ℝ) ^ 2 / (g : ℝ) ≤ M ^ 2 := (div_le_iff₀ hg0).mpr hsq
  have hm := hmg n 2 1 (by norm_num) (by norm_num) (by norm_num) hn hsg
  simp only [Nat.reduceSub, Nat.cast_one, one_mul, pow_one] at hm
  calc
    _ ≤ _ := hm
    _ = (((D * 2 : ℕ) : ℝ) ^ (D * 2)) * ((n + 1 : ℝ) ^ 2 / (g : ℝ)) := by ring
    _ ≤ (((D * 2 : ℕ) : ℝ) ^ (D * 2)) * M ^ 2 :=
      mul_le_mul_of_nonneg_left hscale (by positivity)
    _ ≤ (g : ℝ) := by nlinarith

end WP.V5.Spectral.CriticalMeanProof
