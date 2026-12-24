import Papers.WP.Proof.Analysis.GevreyOneSequence
import Papers.WP.Proof.HigherOrder.EndpointFallingReexpansion

/-! Extend a genuine Gevrey-one sequence beyond its original order window.
The conclusion is obtained from its proved coefficient bounds and its zeroth
order estimate; no desired error estimate is assumed outside the window. -/
noncomputable section
namespace WP.Analysis
open Filter PowerSeries
open scoped Topology

lemma factorial_monomial_large_order (N j : ℕ) (hj : j ≤ N)
    (B D h : ℝ) (hB : 0 ≤ B) (hD : 0 ≤ D) (hh : 0 ≤ h)
    (hlarge : h ≤ D*(N:ℝ)) :
    B^j*(j.factorial:ℝ)*h^(N-j) ≤
      ((B+D+1)*Real.exp 1)^N*(N.factorial:ℝ) := by
  let E : ℝ := B+D+1
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hBE : B ≤ E := by dsimp [E]; linarith
  have hDE : D ≤ E := by dsimp [E]; linarith
  have hpow : B^j*D^(N-j) ≤ E^N := by
    calc
      _ ≤ E^j*E^(N-j) := mul_le_mul
        (pow_le_pow_left₀ hB hBE _) (pow_le_pow_left₀ hD hDE _)
        (by positivity) (by positivity)
      _ = _ := by rw [←pow_add, Nat.add_sub_of_le hj]
  calc
    _ ≤ B^j*(j.factorial:ℝ)*(D*(N:ℝ))^(N-j) := by gcongr
    _ = (B^j*D^(N-j))*((j.factorial:ℝ)*(N:ℝ)^(N-j)) := by rw [mul_pow]; ring
    _ ≤ E^N*(Real.exp (N:ℝ)*(N.factorial:ℝ)) :=
      mul_le_mul hpow (WP.HigherOrder.factorial_power_shift_bound N j hj)
        (by positivity) (by positivity)
    _ = _ := by
      have hexp : Real.exp (N:ℝ) = (Real.exp 1)^N := by
        simp
      rw [hexp, mul_pow]
      dsimp [E]
      ring

lemma large_order_truncation_bound (f : WP.HigherOrder.Series)
    (A B D M F h : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hM : 0 ≤ M) (hh : 0 < h)
    (hf : ∀ j : ℕ, |PowerSeries.coeff j f| ≤ A*B^j*(j.factorial:ℝ))
    (hF : |F| ≤ M) (N : ℕ) (hN : 1 ≤ N) (hlarge : h ≤ D*(N:ℝ)) :
    |F-∑ j ∈ Finset.range N, PowerSeries.coeff j f/h^j| ≤
      (M+A)*(2*(B+D+1)*Real.exp 1)^N*(N.factorial:ℝ)/h^N := by
  let R : ℝ := ((B+D+1)*Real.exp 1)^N*(N.factorial:ℝ)/h^N
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hR1 : 1 ≤ R := by
    have hm := factorial_monomial_large_order N 0 (by omega) B D h hB hD hh.le hlarge
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, Nat.sub_zero] at hm
    exact (le_div_iff₀ (pow_pos hh _)).mpr (by simpa using hm)
  have hterm (j : ℕ) (hj : j ∈ Finset.range N) :
      |PowerSeries.coeff j f/h^j| ≤ A*R := by
    have hjN : j ≤ N := (Finset.mem_range.mp hj).le
    have heq : |PowerSeries.coeff j f/h^j| =
        |PowerSeries.coeff j f| * h^(N-j)/h^N := by
      rw [abs_div, abs_of_pos (pow_pos hh _)]
      have hp : h^N = h^j*h^(N-j) := by rw [←pow_add, Nat.add_sub_of_le hjN]
      rw [hp]
      field_simp
    rw [heq]
    calc
      _ ≤ (A*B^j*(j.factorial:ℝ))*h^(N-j)/h^N := by gcongr; exact hf j
      _ = A*(B^j*(j.factorial:ℝ)*h^(N-j))/h^N := by ring
      _ ≤ A*(((B+D+1)*Real.exp 1)^N*(N.factorial:ℝ))/h^N := by
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left
            (factorial_monomial_large_order N j hjN B D h hB hD hh.le hlarge) hA)
          (pow_nonneg hh.le _)
      _ = _ := by dsimp [R]; ring
  have hNat : (N:ℝ) ≤ (2:ℝ)^N := by
    exact_mod_cast (show N ≤ (2:ℕ)^N from Nat.le_of_lt Nat.lt_two_pow_self)
  have htwo : (1:ℝ) ≤ 2^N := one_le_pow₀ (by norm_num)
  calc
    _ ≤ |F| + |∑ j ∈ Finset.range N, PowerSeries.coeff j f/h^j| := abs_sub _ _
    _ ≤ M + ∑ j ∈ Finset.range N, |PowerSeries.coeff j f/h^j| :=
      add_le_add hF (Finset.abs_sum_le_sum_abs _ _)
    _ ≤ M + ∑ _j ∈ Finset.range N, A*R := by
      gcongr with j hj
      exact hterm j hj
    _ = M+(N:ℝ)*(A*R) := by simp
    _ ≤ M*R+(N:ℝ)*(A*R) := by nlinarith
    _ ≤ M*((2:ℝ)^N*R)+(2:ℝ)^N*(A*R) := by
      exact add_le_add (mul_le_mul_of_nonneg_left
        (by nlinarith : R ≤ (2:ℝ)^N*R) hM)
        (mul_le_mul_of_nonneg_right hNat (mul_nonneg hA hR))
    _ = _ := by
      dsimp [R]
      simp only [mul_pow]
      ring

/-- A genuine Gevrey-one expansion controls every order after increasing its
constants. Finitely many positive-scale indices are absorbed using their actual
values. In particular a prescribed common window can be chosen before any
auxiliary parameter on which the original sequence constants depend. -/
lemma GevreyOneSequence.all_orders (scale F : ℕ → ℝ)
    (hs : Tendsto scale atTop atTop) (f : WP.HigherOrder.Series)
    (hF : GevreyOneSequence scale F f) :
    ∃ C B : ℝ, 0 < C ∧ 0 < B ∧ ∀ n : ℕ, 0 < scale n → ∀ K : ℕ,
      |F n-inversePowerTruncation f K (scale n)| ≤
        C*B^(K+1)*((K+1).factorial:ℝ)/(scale n)^(K+1) := by
  obtain ⟨A,b,hA,hb,hcoeff⟩ := hF.coeff_bound scale F hs f
  obtain ⟨C,B,c,N₀,hC,hB,hc,herr⟩ := hF
  obtain ⟨N₁,hN₁⟩ := eventually_atTop.1 (hs.eventually (eventually_ge_atTop 1))
  let N : ℕ := max N₀ N₁
  let T : ℝ := (∑ n ∈ Finset.range N, (|F n|+|scale n|))+1
  have hT : 0 < T := by dsimp [T]; positivity
  let D : ℝ := c⁻¹+T
  have hD : 0 < D := by dsimp [D]; positivity
  let M : ℝ := |PowerSeries.coeff 0 f|+C*B+T
  have hM : 0 < M := by dsimp [M]; positivity
  let B' : ℝ := B+2*(b+D+1)*Real.exp 1+1
  let C' : ℝ := C+M+A+1
  have hB' : 0 < B' := by dsimp [B']; positivity
  have hC' : 0 < C' := by dsimp [C']; positivity
  have hBB' : B ≤ B' := by
    have hp : 0 ≤ 2*(b+D+1)*Real.exp 1 := by positivity
    dsimp [B']; linarith
  have hbB' : 2*(b+D+1)*Real.exp 1 ≤ B' := by dsimp [B']; linarith
  have hCC' : C ≤ C' := by dsimp [C']; linarith
  have hMC' : M+A ≤ C' := by dsimp [C']; linarith
  refine ⟨C',B',hC',hB',?_⟩
  intro n hn K
  by_cases hsmall : N ≤ n ∧ (K:ℝ) ≤ c*scale n
  · apply ((herr n ((le_max_left _ _).trans hsmall.1)).2 K hsmall.2).trans
    gcongr
  · have hvalue : |F n| ≤ M := by
      by_cases hnN : N ≤ n
      · have hscale : 1 ≤ scale n := hN₁ n ((le_max_right _ _).trans hnN)
        have hz := (herr n ((le_max_left _ _).trans hnN)).2 0
          (by simpa using (mul_pos hc hn).le)
        simp only [inversePowerTruncation, Finset.sum_range_one, pow_zero, div_one,
          zero_add, pow_one, Nat.factorial_one, Nat.cast_one, mul_one] at hz
        have hval : |F n| ≤ C*B/scale n+|PowerSeries.coeff 0 f| := by
          calc
            _ = |(F n-PowerSeries.coeff 0 f)+PowerSeries.coeff 0 f| := by congr 1; ring
            _ ≤ |F n-PowerSeries.coeff 0 f|+|PowerSeries.coeff 0 f| := abs_add_le _ _
            _ ≤ _ := add_le_add hz le_rfl
        have hd := div_le_self (mul_nonneg hC.le hB.le) hscale
        dsimp [M]
        linarith
      · have hsum : |F n|+|scale n| ≤
            ∑ m ∈ Finset.range N, (|F m|+|scale m|) :=
          Finset.single_le_sum (f := fun m : ℕ => |F m|+|scale m|)
            (fun m _ => add_nonneg (abs_nonneg _) (abs_nonneg _))
            (Finset.mem_range.mpr (by omega))
        dsimp [M,T]
        nlinarith [abs_nonneg (scale n), abs_nonneg (PowerSeries.coeff 0 f), mul_pos hC hB]
    have hlarge : scale n ≤ D*((K+1:ℕ):ℝ) := by
      by_cases hnN : N ≤ n
      · have hK : c*scale n < (K:ℝ) := by
          have : ¬(K:ℝ) ≤ c*scale n := fun he => hsmall ⟨hnN,he⟩
          exact lt_of_not_ge this
        have hch : scale n ≤ c⁻¹*(K:ℝ) := by
          have he : scale n ≤ (K:ℝ)/c := (le_div_iff₀ hc).mpr (by linarith)
          simpa only [div_eq_mul_inv, mul_comm] using he
        have hcd : c⁻¹ ≤ D := by dsimp [D]; linarith
        have hk : (K:ℝ) ≤ ((K+1:ℕ):ℝ) := by norm_num
        exact hch.trans (mul_le_mul hcd hk (by positivity) hD.le)
      · have hsum : |F n|+|scale n| ≤
            ∑ m ∈ Finset.range N, (|F m|+|scale m|) :=
          Finset.single_le_sum (f := fun m : ℕ => |F m|+|scale m|)
            (fun m _ => add_nonneg (abs_nonneg _) (abs_nonneg _))
            (Finset.mem_range.mpr (by omega))
        have hscaleT : scale n ≤ T := by
          dsimp [T]
          linarith [le_abs_self (scale n), abs_nonneg (F n)]
        have hTD : T ≤ D := by dsimp [D]; exact le_add_of_nonneg_left (inv_nonneg.mpr hc.le)
        have hK : (1:ℝ) ≤ ((K+1:ℕ):ℝ) := by norm_num
        exact hscaleT.trans (hTD.trans (by nlinarith))
    have he := large_order_truncation_bound f A b D M (F n) (scale n)
      hA.le hb.le hD.le hM.le hn hcoeff hvalue (K+1) (by omega) hlarge
    apply he.trans
    change (M+A)*(2*(b+D+1)*Real.exp 1)^(K+1)*((K+1).factorial:ℝ)/(scale n)^(K+1) ≤ _
    gcongr

end WP.Analysis
