import Papers.WP.Proof.Spectral.Huang.Mean.WeightedExtension.DyadicLimits

noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.WeightedExtension
open Set Filter Polynomial WP.V5.Task2.CriticalMoving
open scoped _root_.Topology

lemma polynomial_smooth (p : Polynomial ℝ) : ContDiff ℝ (⊤ : ℕ∞) (fun x => p.eval x) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa only [Polynomial.eval_add] using hp.add hq
  | monomial n r =>
    simpa only [Polynomial.eval_monomial] using
      (contDiff_const.mul (contDiff_id.pow n) : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ => r*x^n))

lemma extension_polynomial (a : ℝ) (ha : 0<a) (r : ℕ) (C : ℝ) (hC : 0<C)
    (rate : ∀ f : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) f → ∀ Q : ℕ, 1≤Q → ∀ x∈Icc 0 a,
      |(shiftedChebyshevTruncation a f Q).eval x-f x| ≤
        (C*compactDerivativeNorm a (r+4) f)/(Q:ℝ)^(r+2))
    (A : ℝ) (hA : 0≤A) (F : Polynomial ℝ →ₗ[ℝ] ℝ)
    (bound : ∀ (Q : ℕ) (p : Polynomial ℝ) (Z : ℝ), 1≤Q →
      (Polynomial.X*p).natDegree≤Q → 0≤Z → (∀ x∈Icc 0 a,|p.eval x|≤Z) →
        |F p|≤A*(Q:ℝ)^r*Z)
    (p : Polynomial ℝ) : extension a F (fun x => p.eval x)=F p := by
  let f : ℝ → ℝ := fun x => p.eval x
  have hf : ContDiff ℝ (⊤ : ℕ∞) f := polynomial_smooth p
  let N := compactDerivativeNorm a (r+4) f
  have hN : 0≤N := SmoothCertificate.norm_nonneg a ha.le (r+4) f hf
  have hpowN : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hlarge : ∀ᶠ k : ℕ in atTop, (Polynomial.X*p).natDegree≤2^k :=
    hpowN.eventually (eventually_ge_atTop _)
  have hb : ∀ᶠ k : ℕ in atTop,
      ‖sequence a F f k-F p‖ ≤ (A*C*N)/(2:ℝ)^k := by
    filter_upwards [hlarge] with k hk
    let q : ℕ := 2^k
    have hqN : 1≤q := Nat.one_le_pow _ _ (by norm_num)
    have hq : (1:ℝ)≤q := by exact_mod_cast hqN
    have hq0 : (0:ℝ)<q := by linarith
    have hdeg : (Polynomial.X*(shiftedChebyshevTruncation a f q-p)).natDegree≤q := by
      rw [mul_sub]
      exact (Polynomial.natDegree_sub_le _ _).trans
        (max_le (SmoothCertificate.times_X_natDegree a f q hqN) hk)
    have hp : ∀ x∈Icc 0 a,
        |(shiftedChebyshevTruncation a f q-p).eval x|≤C*N/(q:ℝ)^(r+2) := by
      intro x hx
      simpa only [Polynomial.eval_sub,f] using rate f hf q hqN x hx
    have he := bound q (shiftedChebyshevTruncation a f q-p) (C*N/(q:ℝ)^(r+2))
      hqN hdeg (by positivity) hp
    have halgebra : A*(q:ℝ)^r*(C*N/(q:ℝ)^(r+2))=(A*C*N)/(q:ℝ)^2 := by
      rw [pow_add]
      field_simp
    rw [halgebra] at he
    have hsmall : (A*C*N)/(q:ℝ)^2≤(A*C*N)/(q:ℝ) :=
      div_le_div_of_nonneg_left (by positivity) hq0 (by nlinarith)
    have hh := he.trans hsmall
    simpa only [sequence,Real.norm_eq_abs,map_sub,q,Nat.cast_pow,Nat.cast_ofNat] using hh
  have hlim : Tendsto (fun k : ℕ => (A*C*N)/(2:ℝ)^k) atTop (𝓝 0) :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).const_div_atTop (A*C*N)
  have hzero : Tendsto (fun k => sequence a F f k-F p) atTop (𝓝 0) :=
    squeeze_zero_norm' hb hlim
  have hfp : Tendsto (sequence a F f) atTop (𝓝 (F p)) := by
    simpa only [sub_add_cancel,zero_add] using hzero.add_const (F p)
  exact tendsto_nhds_unique (extension_tendsto a ha r C hC rate A hA F bound f hf) hfp

end WP.V5.Spectral.WeightedExtension
