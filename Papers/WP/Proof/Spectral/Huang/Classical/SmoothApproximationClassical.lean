import Papers.WP.Proof.Spectral.Huang.Mean.SmoothPolynomialCertificate.Complete

/-! Ordinary shifted-Chebyshev approximation only. Primary Huang6.56/6.61,
printedpp55--56, with the complete repeated-integration-by-parts and iterated
Markov argument read locally. No geometric expectation or genus limit is a
field: this is a normal smooth polynomial approximation on the fixed [0,a]. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.CriticalMeanProof
open Real Polynomial Set Filter SmoothCertificate WP.V5.Task2.CriticalMoving
open scoped _root_.Topology

structure SmoothPolynomialApproximation (b : HuangBump) (m : ℕ) (ξ : ℝ → ℝ) where
  polynomial : ℕ → Polynomial ℝ
  error : ℕ → ℝ
  jetError : ℕ → ℝ
  normBound : ℝ
  normBound_nonneg : 0≤normBound
  degree : ∀ Q : ℕ,1≤Q → (Polynomial.X*polynomial Q).natDegree≤Q
  norm : ∀ Q : ℕ,HuangPolynomialBound b (polynomial Q) normBound
  error_nonneg : ∀ Q : ℕ,0≤error Q
  sup_error : ∀ (Q : ℕ) (x : ℝ),x∈Icc 0 (huangMultiplierA b) →
    |(polynomial Q).eval x-ξ x|≤error Q
  jet_error : ∀ Q : ℕ,
    JetBound m (huangMultiplierA b) (fun x=>(polynomial Q).eval x-ξ x) (jetError Q)
  jet_tendsto : Tendsto jetError atTop (𝓝 0)
  rapid : ∀ k : ℕ,∃ C : ℝ,1≤C ∧ ∀ Q : ℕ,1≤Q → error Q≤C/(Q:ℝ)^k

set_option maxHeartbeats 0 in
-- The certificate identifies the same shifted Chebyshev sequence in every error field.
theorem smooth_polynomial_approximation (b : HuangBump) (m : ℕ) (ha : 1<huangMultiplierA b)
    (ξ : ℝ → ℝ) (hξ : ExceptionalTest ξ) :
    Nonempty (SmoothPolynomialApproximation b m ξ) := by
  obtain ⟨C, hC, hdegree, hnorm, herror, hsup, hjet, htend, hrate⟩ :=
    actual_polynomial_certificate (huangMultiplierA b) (zero_lt_one.trans ha) m ξ hξ.1
  exact ⟨{
    polynomial := shiftedChebyshevTruncation (huangMultiplierA b) ξ
    error := SmoothCertificate.error (huangMultiplierA b) ξ 0
    jetError := SmoothCertificate.error (huangMultiplierA b) ξ m
    normBound := C
    normBound_nonneg := hC
    degree := hdegree
    norm := fun Q => ⟨hC, hnorm Q⟩
    error_nonneg := herror
    sup_error := hsup
    jet_error := hjet
    jet_tendsto := htend
    rapid := hrate
  }⟩

end WP.V5.Spectral.CriticalMeanProof
