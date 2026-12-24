import Papers.WP.Proof.Spectral.Huang.Polynomial.HuangPolynomialNorm
import Papers.WP.Proof.Spectral.V5MultiplierStatements

noncomputable section
namespace WP.V5.Spectral.CriticalCountProof
open WP.V5.Task2.CriticalMoving Set MeasureTheory Polynomial Finset

/-- Normal test-function dictionary only. The same b0 and the same physical L
are used; no trace, count, coefficient bound or limit is a field. -/
def bumpMultiplier (b : HuangBump) (L : ℝ) (hL : 0 < L)
    (hs : ∀x,L < |x| → huangBumpConvolution b x=0)
    (hi : (∫u,huangBumpConvolution b u)=1) : HuangMultiplier where
  b₀ := b.toFun
  smooth := b.smooth
  compactSupport := b.compact_support
  even := b.even
  nonneg := b.nonneg
  L := L
  L_pos := hL
  support_h := by
    intro x hx
    change huangBumpConvolution b x ≠ 0 at hx
    by_contra hxi
    have hout : L < |x| := by
      simp only [Set.mem_Icc,not_and_or] at hxi
      rcases hxi with h | h
      · rw [abs_of_neg (by linarith)]
        linarith
      · exact lt_of_lt_of_le (lt_of_not_ge h) (le_abs_self x)
    exact hx (hs x hout)
  integral_h := hi

lemma bumpMultiplier_h (b : HuangBump) (L : ℝ) (hL : 0 < L)
    (hs : ∀x,L < |x| → huangBumpConvolution b x=0) (hi : (∫u,huangBumpConvolution b u)=1) :
    (bumpMultiplier b L hL hs hi).h = huangBumpConvolution b := rfl

lemma bumpMultiplier_endpoint (b : HuangBump) (L : ℝ) (hL : 0 < L)
    (hs : ∀x,L < |x| → huangBumpConvolution b x=0) (hi : (∫u,huangBumpConvolution b u)=1) :
    (bumpMultiplier b L hL hs hi).endpoint = huangMultiplierA b := by
  unfold HuangMultiplier.endpoint HuangMultiplier.imaginaryValue huangMultiplierA
  congr 1
  funext u
  rw [bumpMultiplier_h]
  congr 2
  ring

lemma divX_X_mul (p : Polynomial ℝ) : (Polynomial.X*p).divX=p := by
  ext j
  simp [Polynomial.coeff_divX]

/-- The two literal quotient-norm representations agree exactly. -/
lemma bumpMultiplier_polynomialNorm (b : HuangBump) (L : ℝ) (hL : 0 < L)
    (hs : ∀x,L < |x| → huangBumpConvolution b x=0) (hi : (∫u,huangBumpConvolution b u)=1)
    (p : Polynomial ℝ) :
    (bumpMultiplier b L hL hs hi).polynomialNorm (Polynomial.X*p) = huangPolynomialNorm b p := by
  unfold HuangMultiplier.polynomialNorm huangPolynomialNorm
  rw [bumpMultiplier_endpoint,divX_X_mul]
  congr 1
  ext v
  simp only [Set.mem_ofPred_eq,Set.mem_image]
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨x,hx,rfl⟩
  · rintro ⟨x,hx,rfl⟩
    exact ⟨x,hx,rfl⟩

/-- Independent Huang Lemma6.1, transported to the actual b and actual N_*.
The canonical scalar coefficient-conversion input is reused, not the old
aggregate polynomial-transfer admission. -/
theorem actual_monomial_coefficient_conversion (b : HuangBump) (L : ℝ) (hL : 0 < L)
    (hs : ∀x,L < |x| → huangBumpConvolution b x=0) (hi : (∫u,huangBumpConvolution b u)=1)
    (Q : ℕ) (hQ : 1 ≤ Q) (p : Polynomial ℝ) (hdeg : (Polynomial.X*p).natDegree ≤ Q) :
    (∑j∈Icc 1 Q,|(Polynomial.X*p).coeff j|) ≤ 7^Q*huangPolynomialNorm b p := by
  have hh := HuangMultiplier.monomial_coefficient_conversion (bumpMultiplier b L hL hs hi)
    Q hQ (Polynomial.X*p) (by simp) hdeg
  simpa only [bumpMultiplier_polynomialNorm] using hh

end WP.V5.Spectral.CriticalCountProof
