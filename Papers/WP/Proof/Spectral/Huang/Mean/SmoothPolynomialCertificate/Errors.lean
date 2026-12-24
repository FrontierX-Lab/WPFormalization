import Papers.WP.Proof.Spectral.Huang.Mean.SmoothPolynomialCertificate.NormTools
import Papers.WP.Proof.External.SmoothChebyshevApproximation
import Mathlib.Analysis.SpecificLimits.Basic

noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.SmoothCertificate
open Set Filter Polynomial
open scoped _root_.Topology
open WP.V5.Task2.CriticalMoving CriticalMeanProof

/-- The actual C^m error of the literal degree Q−1 cosine truncation. -/
def error (a : ℝ) (f : ℝ → ℝ) (m Q : ℕ) : ℝ :=
  compactDerivativeNorm a m (fun x => (shiftedChebyshevTruncation a f Q).eval x-f x)

lemma difference_smooth (a : ℝ) (f : ℝ → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f) (Q : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x => (shiftedChebyshevTruncation a f Q).eval x-f x) := by
  have hs (p : Polynomial ℝ) : ContDiff ℝ (⊤ : ℕ∞) (fun x => p.eval x) := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simpa only [Polynomial.eval_add] using hp.add hq
    | monomial n r =>
      simpa only [Polynomial.eval_monomial] using
        (contDiff_const.mul (contDiff_id.pow n) : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ => r*x^n))
  have hp := hs (shiftedChebyshevTruncation a f Q)
  exact hp.sub hf

lemma error_nonneg (a : ℝ) (ha : 0≤a) (f : ℝ → ℝ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (m Q : ℕ) : 0≤error a f m Q :=
  norm_nonneg a ha m _ (difference_smooth a f hf Q)

lemma error_sup (a : ℝ) (f : ℝ → ℝ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (Q : ℕ) (x : ℝ) (hx : x∈Icc 0 a) :
    |(shiftedChebyshevTruncation a f Q).eval x-f x| ≤ error a f 0 Q :=
  abs_le_zero_norm a _ (difference_smooth a f hf Q) x hx

lemma error_jets (a : ℝ) (ha : 0≤a) (f : ℝ → ℝ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (m Q : ℕ) :
    JetBound m a (fun x => (shiftedChebyshevTruncation a f Q).eval x-f x) (error a f m Q) :=
  norm_jetBound a ha m _ (difference_smooth a f hf Q)

/-- Reuse only the already approved generic scalar Chebyshev composition.
No original Huang approximation certificate or moving-test gap is used. -/
lemma error_rate (a : ℝ) (ha : 0<a) (f : ℝ → ℝ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (K m : ℕ) :
    ∃ C : ℝ, 0<C ∧ ∀ Q : ℕ, 1≤Q →
      error a f m Q ≤ (C*compactDerivativeNorm a (K+2*m+2) f)/(Q:ℝ)^K := by
  obtain ⟨C,hC,hbound⟩ := Chebyshev.Classical.smooth_chebyshev_approximation a ha K m
  refine ⟨C,hC,?_⟩
  intro Q hQ
  simpa only [error,zpow_neg,zpow_natCast,div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm]
    using hbound f hf Q hQ

lemma error_tendsto (a : ℝ) (ha : 0<a) (f : ℝ → ℝ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (m : ℕ) :
    Tendsto (fun Q : ℕ => error a f m Q) atTop (𝓝 0) := by
  obtain ⟨C,_hC,hbound⟩ := error_rate a ha f hf 1 m
  apply squeeze_zero' (Eventually.of_forall (fun Q => error_nonneg a ha.le f hf m Q)) _
    (tendsto_const_div_atTop_nhds_zero_nat (C*compactDerivativeNorm a (1+2*m+2) f))
  filter_upwards [eventually_ge_atTop 1] with Q hQ
  simpa only [pow_one] using hbound Q hQ

lemma error_rapid (a : ℝ) (ha : 0<a) (f : ℝ → ℝ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ∀ k : ℕ, ∃ C : ℝ, 1≤C ∧ ∀ Q : ℕ, 1≤Q → error a f 0 Q ≤ C/(Q:ℝ)^k := by
  intro k
  obtain ⟨C,_hC,hbound⟩ := error_rate a ha f hf k 0
  let D := C*compactDerivativeNorm a (k+2) f
  refine ⟨max 1 D,le_max_left _ _,?_⟩
  intro Q hQ
  have hb : error a f 0 Q ≤ D/(Q:ℝ)^k := by simpa [D] using hbound Q hQ
  exact hb.trans (div_le_div_of_nonneg_right (le_max_right _ _) (pow_nonneg (Nat.cast_nonneg _) _))

end WP.V5.Spectral.SmoothCertificate
