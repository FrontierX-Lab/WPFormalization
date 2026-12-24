import Papers.WP.Proof.Spectral.Huang.Scalar.RawNearSeries
import Papers.WP.Proof.Spectral.Huang.Raw.CappedFactorials

noncomputable section
set_option autoImplicit false
namespace WP.V5.Stage1.CriticalMovingNumerics
open Finset

theorem factorialPair_half_step (K i : ℕ) (hi : i < K/3) :
    (((i+1).factorial : ℝ)*((K-(i+1)).factorial : ℝ)) ≤
      ((i.factorial : ℝ)*((K-i).factorial : ℝ))/2 := by
  have hiK : i+1 ≤ K := by omega
  have hsub : K-i=(K-(i+1))+1 := by omega
  have hrec : (((i+1).factorial : ℝ)*((K-(i+1)).factorial : ℝ))*(K-i : ℕ) =
      ((i.factorial : ℝ)*((K-i).factorial : ℝ))*(i+1 : ℕ) := by
    rw [Nat.factorial_succ,hsub,Nat.factorial_succ]
    push_cast
    ring
  have hcoef : (2 : ℝ)*(i+1 : ℕ) ≤ (K-i : ℕ) := by
    exact_mod_cast (show 2*(i+1) ≤ K-i by omega)
  have hden : (0 : ℝ) < (K-i : ℕ) := by exact_mod_cast (show 0 < K-i by omega)
  apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).2
  apply (mul_le_mul_iff_left₀ hden).mp
  have hh := mul_le_mul_of_nonneg_left hcoef
    (show 0 ≤ (i.factorial : ℝ)*((K-i).factorial : ℝ) by positivity)
  nlinarith

theorem half_decay_term (a : ℕ → ℝ) (q u : ℕ) (hqu : q ≤ u)
    (hstep : ∀ i, q ≤ i → i < u → a (i+1) ≤ a i/2) :
    a u ≤ (1/2 : ℝ)^(u-q)*a q := by
  have h (d : ℕ) : q+d ≤ u → a (q+d) ≤ (1/2 : ℝ)^d*a q := by
    induction d with
    | zero => simp
    | succ d ih =>
      intro hd
      calc
        _ ≤ a (q+d)/2 := by
          simpa only [Nat.add_assoc] using hstep (q+d) (by omega) (by omega)
        _ ≤ ((1/2 : ℝ)^d*a q)/2 := div_le_div_of_nonneg_right (ih (by omega)) (by norm_num)
        _ = _ := by rw [pow_succ]; ring
  simpa only [Nat.add_sub_of_le hqu] using h (u-q) (by omega)

/-- A uniform literal two-factor endpoint estimate. Both source restrictions
are retained in the downstream tail theorem; this scalar step needs only 4q<=K. -/
theorem factorial_endpoint_sum (K q : ℕ) (hq : 1 ≤ q) (hqK : q ≤ K/4) :
    (∑ i ∈ Icc q (K-q), (i.factorial : ℝ)*((K-i).factorial : ℝ)) ≤
      16*(q.factorial : ℝ)*((K-q).factorial : ℝ) := by
  let f : ℕ → ℝ := fun i => (i.factorial : ℝ)*((K-i).factorial : ℝ)
  let u := K/3
  let s := Icc q (K-q)
  have hqu : q ≤ u := by dsimp [u]; omega
  have huK : u ≤ K-q := by dsimp [u]; omega
  have hf (i : ℕ) : 0 ≤ f i := by dsimp [f]; positivity
  have hstep : ∀ i, q ≤ i → i < u → f (i+1) ≤ f i/2 := by
    intro i _ hi
    exact factorialPair_half_step K i hi
  have hleft : (∑ i ∈ Icc q u, f i) ≤ 2*f q :=
    WP.V5.Spectral.RawFollowup.finite_half_interval f q u hf hstep
  have hdec := half_decay_term f q u hqu hstep
  have hscale : ((K+1 : ℕ) : ℝ)*(1/2 : ℝ)^(u-q) ≤ 12 := by
    have hnat : K+1 ≤ 12*((u-q)+1) := by dsimp [u] at *; omega
    have hpow : ((u-q+1 : ℕ) : ℝ) ≤ (2 : ℝ)^(u-q) := by
      exact_mod_cast (u-q).lt_two_pow_self
    have hbound : ((K+1 : ℕ) : ℝ) ≤ 12*(2 : ℝ)^(u-q) := by
      have hh : ((K+1 : ℕ) : ℝ) ≤ 12*((u-q+1 : ℕ) : ℝ) := by exact_mod_cast hnat
      linarith
    rw [div_pow,one_pow,mul_one_div]
    exact (div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ)^(u-q))).2 hbound
  have hmiddleTerm (i : ℕ) (hi : i ∈ s) (hmid : u < i ∧ u < K-i) : f i ≤ f u := by
    have hiK : i ≤ K := by have := (mem_Icc.mp hi).2; omega
    have hp := WP.V5.Spectral.RawFollowup.factorial_pair_cap i (K-i) (K-u)
      (by omega) (by omega) (by omega)
    have he : i+(K-i)-(K-u)=u := by omega
    simpa only [he,f,mul_comm] using hp
  have hmiddle : (∑ i ∈ s, if u < i ∧ u < K-i then f i else 0) ≤ 12*f q := by
    calc
      _ ≤ ∑ _i ∈ s, f u := by
        apply sum_le_sum
        intro i hi
        split_ifs with h
        · exact hmiddleTerm i hi h
        · exact hf u
      _ = (s.card : ℝ)*f u := by simp
      _ ≤ ((K+1 : ℕ) : ℝ)*f u := by
        apply mul_le_mul_of_nonneg_right _ (hf u)
        exact_mod_cast (show s.card ≤ K+1 by dsimp [s]; rw [Nat.card_Icc]; omega)
      _ ≤ ((K+1 : ℕ) : ℝ)*((1/2 : ℝ)^(u-q)*f q) :=
        mul_le_mul_of_nonneg_left hdec (by positivity)
      _ = (((K+1 : ℕ) : ℝ)*(1/2 : ℝ)^(u-q))*f q := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hscale (hf q)
  have hL : (∑ i ∈ s, if i ≤ u then f i else 0) ≤ 2*f q := by
    have he : s.filter (fun i => i ≤ u) = Icc q u := by
      ext i
      simp only [s,mem_filter,mem_Icc]
      omega
    rw [← sum_filter,he]
    exact hleft
  have hR : (∑ i ∈ s, if K-i ≤ u then f i else 0) ≤ 2*f q := by
    have he : s.filter (fun i => K-i ≤ u) = Icc (K-u) (K-q) := by
      ext i
      simp only [s,mem_filter,mem_Icc]
      omega
    rw [←sum_filter,he]
    have hsym : (∑ i ∈ Icc (K-u) (K-q), f i) = ∑ i ∈ Icc q u, f i := by
      apply sum_bij (fun i _ => K-i)
      · intro i hi
        simp only [mem_Icc] at hi ⊢
        omega
      · intro i hi j hj heq
        simp only [mem_Icc] at hi hj
        omega
      · intro i hi
        refine ⟨K-i,?_,?_⟩ <;> simp only [mem_Icc] at hi ⊢ <;> omega
      · intro i hi
        have hiK : i ≤ K := by have := (mem_Icc.mp hi).2; omega
        dsimp [f]
        rw [Nat.sub_sub_self hiK,mul_comm]
    rw [hsym]
    exact hleft
  have hcover : (∑ i ∈ s, f i) ≤
      (∑ i ∈ s, if i ≤ u then f i else 0)+
      (∑ i ∈ s, if K-i ≤ u then f i else 0)+
      (∑ i ∈ s, if u < i ∧ u < K-i then f i else 0) := by
    rw [←sum_add_distrib,←sum_add_distrib]
    apply sum_le_sum
    intro i _
    split_ifs <;> try { nlinarith [hf i] }
    all_goals omega
  change (∑ i ∈ s, f i) ≤ _
  calc
    _ ≤ 16*f q := by linarith
    _ = _ := by dsimp [f]; ring

end WP.V5.Stage1.CriticalMovingNumerics
