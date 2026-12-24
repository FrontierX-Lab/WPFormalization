import Papers.WP.Proof.Spectral.Huang.Mean.SmoothPolynomialCertificate.Errors

noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.SmoothCertificate
open Set Filter Polynomial
open scoped _root_.Topology
open WP.V5.Task2.CriticalMoving CriticalMeanProof

lemma uniform_truncation_bound (a : ℝ) (ha : 0<a) (f : ℝ → ℝ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ∃ B : ℝ, 0≤B ∧ ∀ (Q : ℕ) (x : ℝ), x∈Icc 0 a →
      |(shiftedChebyshevTruncation a f Q).eval x| ≤ B := by
  obtain ⟨C,hC,herror⟩ := error_rapid a ha f hf 0
  let B := C+compactDerivativeNorm a 0 f
  have hB : 0≤B := add_nonneg (zero_le_one.trans hC) (norm_nonneg a ha.le 0 f hf)
  refine ⟨B,hB,?_⟩
  intro Q x hx
  by_cases hQ0 : Q=0
  · subst Q
    simpa [shiftedChebyshevTruncation] using hB
  · have hQ : 1≤Q := by omega
    have he : error a f 0 Q ≤ C := by simpa only [pow_zero,div_one] using herror Q hQ
    have hs := error_sup a f hf Q x hx
    have hf0 := abs_le_zero_norm a f hf x hx
    have ht : |(shiftedChebyshevTruncation a f Q).eval x| ≤
        |(shiftedChebyshevTruncation a f Q).eval x-f x|+|f x| := by
      calc
        _ = |((shiftedChebyshevTruncation a f Q).eval x-f x)+f x| := by congr 1;ring
        _ ≤ _ := abs_add_le _ _
    dsimp [B]
    linarith

/-- Complete literal finite-Q certificate. Both error sequences and polynomial
are fixed by their actual definitions; no approximation/error result is an input.
The certificate applies to arbitrary smooth f, including f(a) nonzero. -/
theorem actual_polynomial_certificate (a : ℝ) (ha : 0<a) (m : ℕ) (f : ℝ → ℝ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ∃ B : ℝ, 0≤B ∧
      (∀ Q : ℕ,1≤Q → (Polynomial.X*shiftedChebyshevTruncation a f Q).natDegree≤Q) ∧
      (∀ (Q : ℕ) (x : ℝ),x∈Icc 0 a → |(shiftedChebyshevTruncation a f Q).eval x|≤B) ∧
      (∀ Q : ℕ,0≤error a f 0 Q) ∧
      (∀ (Q : ℕ) (x : ℝ),x∈Icc 0 a → |(shiftedChebyshevTruncation a f Q).eval x-f x|≤error a f 0 Q) ∧
      (∀ Q : ℕ,JetBound m a (fun x => (shiftedChebyshevTruncation a f Q).eval x-f x) (error a f m Q)) ∧
      Tendsto (fun Q : ℕ => error a f m Q) atTop (𝓝 0) ∧
      ∀ k : ℕ,∃ C : ℝ,1≤C ∧ ∀ Q : ℕ,1≤Q → error a f 0 Q≤C/(Q:ℝ)^k := by
  obtain ⟨B,hB,hbound⟩ := uniform_truncation_bound a ha f hf
  exact ⟨B,hB,times_X_natDegree a f,hbound,error_nonneg a ha.le f hf 0,
    error_sup a f hf,error_jets a ha.le f hf m,error_tendsto a ha f hf m,
    error_rapid a ha f hf⟩

end WP.V5.Spectral.SmoothCertificate
