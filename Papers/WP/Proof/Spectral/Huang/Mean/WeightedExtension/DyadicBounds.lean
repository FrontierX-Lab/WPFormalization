import Papers.WP.Proof.Spectral.Huang.Mean.WeightedExtension.ApproximationBounds

noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.WeightedExtension
open Set Filter Polynomial WP.V5.Task2.CriticalMoving
open scoped Topology

/-- Actual dyadic cosine projections, before applying a polynomial functional. -/
def sequence (a : ℝ) (F : Polynomial ℝ →ₗ[ℝ] ℝ) (f : ℝ → ℝ) (k : ℕ) : ℝ :=
  F (shiftedChebyshevTruncation a f (2^k))

/-- This total definition is used on smooth functions only in the certificate. -/
def extension (a : ℝ) (F : Polynomial ℝ →ₗ[ℝ] ℝ) (f : ℝ → ℝ) : ℝ :=
  limUnder atTop (sequence a F f)

lemma dyadic_increment_bound (a : ℝ) (ha : 0<a) (r : ℕ) (C : ℝ) (hC : 0<C)
    (rate : ∀ f : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) f → ∀ Q : ℕ, 1≤Q → ∀ x∈Icc 0 a,
      |(shiftedChebyshevTruncation a f Q).eval x-f x| ≤
        (C*compactDerivativeNorm a (r+4) f)/(Q:ℝ)^(r+2))
    (A : ℝ) (hA : 0≤A) (F : Polynomial ℝ →ₗ[ℝ] ℝ)
    (bound : ∀ (Q : ℕ) (p : Polynomial ℝ) (Z : ℝ), 1≤Q →
      (Polynomial.X*p).natDegree≤Q → 0≤Z → (∀ x∈Icc 0 a,|p.eval x|≤Z) →
        |F p|≤A*(Q:ℝ)^r*Z)
    (f : ℝ → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f) (k : ℕ) :
    dist (sequence a F f k) (sequence a F f (k+1)) ≤
      (A*2^(r+1)*C*compactDerivativeNorm a (r+4) f)*(1/2)^k := by
  let q : ℕ := 2^k
  let N := compactDerivativeNorm a (r+4) f
  have hqN : 1≤q := Nat.one_le_pow _ _ (by norm_num)
  have hq : (1:ℝ)≤q := by exact_mod_cast hqN
  have hq0 : (0:ℝ)<q := by linarith
  have hN : 0≤N := SmoothCertificate.norm_nonneg a ha.le (r+4) f hf
  have hnext : 2^(k+1)=2*q := by dsimp [q];rw [pow_succ];omega
  let p := shiftedChebyshevTruncation a f (2*q)-shiftedChebyshevTruncation a f q
  have hdegree : (Polynomial.X*p).natDegree≤2*q := by
    dsimp [p]
    rw [mul_sub]
    exact (Polynomial.natDegree_sub_le _ _).trans (max_le
      (SmoothCertificate.times_X_natDegree a f (2*q) (by omega))
      ((SmoothCertificate.times_X_natDegree a f q hqN).trans (by omega)))
  have hden : (q:ℝ)^(r+2)≤(2*(q:ℝ))^(r+2) :=
    pow_le_pow_left₀ (by positivity) (by linarith) _
  have hdiv : (C*N)/(2*(q:ℝ))^(r+2)≤(C*N)/(q:ℝ)^(r+2) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) hden
  have hp : ∀ x∈Icc 0 a,|p.eval x|≤2*C*N/(q:ℝ)^(r+2) := by
    intro x hx
    have h1 := rate f hf (2*q) (by omega) x hx
    have h0 := rate f hf q hqN x hx
    simp only [Nat.cast_mul,Nat.cast_ofNat] at h1
    have ht : |p.eval x|≤
        |(shiftedChebyshevTruncation a f (2*q)).eval x-f x|+
        |(shiftedChebyshevTruncation a f q).eval x-f x| := by
      dsimp [p]
      rw [Polynomial.eval_sub]
      have hh := abs_sub_le ((shiftedChebyshevTruncation a f (2*q)).eval x)
        (f x) ((shiftedChebyshevTruncation a f q).eval x)
      rwa [abs_sub_comm (f x) ((shiftedChebyshevTruncation a f q).eval x)] at hh
    change _ ≤ C*N/(2*(q:ℝ))^(r+2) at h1
    change _ ≤ C*N/(q:ℝ)^(r+2) at h0
    exact ht.trans ((add_le_add (h1.trans hdiv) h0).trans_eq (by ring))
  have hb := bound (2*q) p (2*C*N/(q:ℝ)^(r+2)) (by omega) hdegree (by positivity) hp
  have he : A*((2*q:ℕ):ℝ)^r*(2*C*N/(q:ℝ)^(r+2)) =
      (A*2^(r+1)*C*N)/(q:ℝ)^2 := by
    simp only [Nat.cast_mul,Nat.cast_ofNat,mul_pow,pow_succ]
    field_simp
  have ht : 0≤A*2^(r+1)*C*N := by positivity
  have hsmall : (A*2^(r+1)*C*N)/(q:ℝ)^2 ≤ (A*2^(r+1)*C*N)/(q:ℝ) :=
    div_le_div_of_nonneg_left ht hq0 (by nlinarith)
  have hpow : (1/2:ℝ)^k=1/(q:ℝ) := by dsimp [q];simp
  rw [he] at hb
  have hs : dist (sequence a F f k) (sequence a F f (k+1))=|F p| := by
    rw [Real.dist_eq,abs_sub_comm]
    simp only [sequence,hnext,p,map_sub]
    rfl
  rw [hs,hpow]
  simpa only [div_eq_mul_inv,one_mul,N] using hb.trans hsmall

lemma initial_bound (a : ℝ) (ha : 0<a) (r : ℕ) (C : ℝ) (hC : 0<C)
    (rate : ∀ f : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) f → ∀ Q : ℕ, 1≤Q → ∀ x∈Icc 0 a,
      |(shiftedChebyshevTruncation a f Q).eval x-f x| ≤
        (C*compactDerivativeNorm a (r+4) f)/(Q:ℝ)^(r+2))
    (A : ℝ) (_hA : 0≤A) (F : Polynomial ℝ →ₗ[ℝ] ℝ)
    (bound : ∀ (Q : ℕ) (p : Polynomial ℝ) (Z : ℝ), 1≤Q →
      (Polynomial.X*p).natDegree≤Q → 0≤Z → (∀ x∈Icc 0 a,|p.eval x|≤Z) →
        |F p|≤A*(Q:ℝ)^r*Z)
    (f : ℝ → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    |sequence a F f 0|≤A*(C+1)*compactDerivativeNorm a (r+4) f := by
  let N := compactDerivativeNorm a (r+4) f
  have hN : 0≤N := SmoothCertificate.norm_nonneg a ha.le (r+4) f hf
  have hp : ∀ x∈Icc 0 a,|(shiftedChebyshevTruncation a f 1).eval x|≤(C+1)*N := by
    intro x hx
    have he := rate f hf 1 le_rfl x hx
    simp only [Nat.cast_one,one_pow,div_one] at he
    have hf0 := SmoothCertificate.deriv_le_norm a (r+4) f hf 0 (Nat.zero_le _) x hx
    simp only [iteratedDeriv_zero] at hf0
    calc
      _ ≤ |(shiftedChebyshevTruncation a f 1).eval x-f x|+|f x| := by
        calc
          _ = |((shiftedChebyshevTruncation a f 1).eval x-f x)+f x| := by congr 1;ring
          _ ≤ _ := abs_add_le _ _
      _ ≤ (C+1)*N := by change _ ≤ C*N at he;change _ ≤ N at hf0;nlinarith
  have hb := bound 1 (shiftedChebyshevTruncation a f 1) ((C+1)*N) le_rfl
    (SmoothCertificate.times_X_natDegree a f 1 le_rfl) (by positivity) hp
  simpa only [sequence,pow_zero,Nat.cast_one,one_pow,mul_one,mul_assoc] using hb

end WP.V5.Spectral.WeightedExtension
