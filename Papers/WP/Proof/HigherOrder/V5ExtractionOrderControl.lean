import Papers.WP.Proof.Analysis.GevreyOneOptimalTruncation
import Papers.WP.Proof.Analysis.GaussianGevreyConvolution

/-! Exact single-factorial convolution and finite-amplitude control in the
linear extraction-order window. No paper-specific remainder is assumed. -/
noncomputable section
namespace WP.Analysis.V5

lemma factorial_convolution (s N : ℕ) :
    (s.factorial : ℝ) * (N.factorial : ℝ) ≤ ((s + N).factorial : ℝ) := by
  exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos (s + N))
    (Nat.factorial_mul_factorial_dvd_factorial_add s N)

lemma gaussian_gevrey_one_convolution (B D:ℝ) (hB:0≤B) (hD:0≤D) (K:ℕ) :
    (∑s∈Finset.range (K+1),B^s*(s.factorial:ℝ)*D^(K+1-s)*((K+1-s).factorial:ℝ))≤
      (2*max B D)^(K+1)*((K+1).factorial:ℝ) := by
  let E:ℝ := max B D
  have hE:0≤E := hB.trans (le_max_left _ _)
  have hterm (s:ℕ) (hs:s∈Finset.range (K+1)) :
      B^s*(s.factorial:ℝ)*D^(K+1-s)*((K+1-s).factorial:ℝ)≤
        E^(K+1)*((K+1).factorial:ℝ) := by
    have hsK:s≤K+1 := (Finset.mem_range.mp hs).le
    have hplus:s+(K+1-s)=K+1 := Nat.add_sub_of_le hsK
    have hp:B^s*D^(K+1-s)≤E^(K+1) := by
      calc _ ≤ E^s*E^(K+1-s) := mul_le_mul
                (pow_le_pow_left₀ hB (le_max_left B D) s)
                (pow_le_pow_left₀ hD (le_max_right B D) _) (by positivity) (by positivity)
           _ = E^(K+1) := by rw [←pow_add,hplus]
    have hf:=factorial_convolution s (K+1-s)
    rw [hplus] at hf
    calc _ = (B^s*D^(K+1-s))*((s.factorial:ℝ)*((K+1-s).factorial:ℝ)) := by ring
         _ ≤ _ := mul_le_mul hp hf (by positivity) (by positivity)
  calc _ ≤ ∑_s∈Finset.range (K+1),E^(K+1)*((K+1).factorial:ℝ) := Finset.sum_le_sum hterm
       _ = (K+1:ℕ)*(E^(K+1)*((K+1).factorial:ℝ)) := by simp
       _ ≤ (2:ℝ)^(K+1)*(E^(K+1)*((K+1).factorial:ℝ)) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact_mod_cast (Nat.le_of_lt (Nat.lt_two_pow_self (n:=K+1)))
       _ = _ := by rw [mul_pow];dsimp only [E];ring

lemma gaussian_gevrey_one_unused_tail (B h:ℝ) (hB:0≤B) (hh:0<h) (J K:ℕ)
    (hwindow:B*((J:ℝ)+1)/h≤1/2) :
    (∑n∈Finset.range (J-K),B^(K+1+n)*((K+1+n).factorial:ℝ)/h^(K+1+n))≤
      2*B^(K+1)*((K+1).factorial:ℝ)/h^(K+1) := by
  let t:ℕ→ℝ := fun n=>B^n*(n.factorial:ℝ)/h^n
  have ht0(n:ℕ):0≤t n := by dsimp only [t];positivity
  have hstep (n:ℕ) (hn:n≤J) : t (n+1)≤t n*(1/2) := by
    have hnr:(n:ℝ)+1≤(J:ℝ)+1 := by exact_mod_cast Nat.add_le_add_right hn 1
    have hrat:B*((n:ℝ)+1)/h≤1/2 := by
      apply le_trans _ hwindow
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hnr hB) hh.le
    have he:t (n+1)=t n*(B*((n:ℝ)+1)/h) := by
      dsimp only [t]
      rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,pow_succ,pow_succ]
      field_simp
    rw [he]
    exact mul_le_mul_of_nonneg_left hrat (ht0 n)
  have hterm(n:ℕ)(hn:K+1+n≤J):t (K+1+n)≤t (K+1)*(1/2:ℝ)^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hparent:K+1+n≤J := by omega
      calc _ ≤ t (K+1+n)*(1/2) := by
                  exact hstep (K+1+n) hparent
           _ ≤ (t (K+1)*(1/2:ℝ)^n)*(1/2) :=
                mul_le_mul_of_nonneg_right (ih hparent) (by norm_num)
           _ = _ := by rw [pow_succ];ring
  calc _ ≤ ∑n∈Finset.range (J-K),t (K+1)*(1/2:ℝ)^n := by
            apply Finset.sum_le_sum
            intro n hn
            apply hterm
            have ht:=Finset.mem_range.mp hn
            omega
       _ = t (K+1)*(∑n∈Finset.range (J-K),(1/2:ℝ)^n) := (Finset.mul_sum _ _ _).symm
       _ ≤ t (K+1)*2 := mul_le_mul_of_nonneg_left (gaussian_half_geometric_sum (J-K)) (ht0 _)
       _ = _ := by dsimp only [t];ring

lemma gaussian_gevrey_one_prefix_bound (B h:ℝ) (hB:0≤B) (hh:0<h) (J:ℕ)
    (hwindow:B*((J:ℝ)+1)/h≤1/2) :
    (∑s∈Finset.range (J+1),B^s*(s.factorial:ℝ)/h^s)≤2 := by
  have ht:=gaussian_gevrey_one_unused_tail B h hB hh J 0 hwindow
  simp only [Nat.zero_add,Nat.sub_zero,Nat.factorial_one,Nat.cast_one,pow_one,mul_one] at ht
  rw [Finset.sum_range_succ']
  have hBh:B/h≤1/2 := by
    apply le_trans _ hwindow
    exact div_le_div_of_nonneg_right (by
      have hx:1≤((J:ℝ)+1) := by nlinarith [Nat.cast_nonneg (α:=ℝ) J]
      nlinarith) hh.le
  simp only [pow_zero,Nat.factorial_zero,Nat.cast_one,mul_one,div_one]
  calc _ ≤ 2*B/h+1 := by simpa [Nat.add_comm] using add_le_add_right ht 1
       _ ≤ 2 := by rw [mul_div_assoc];linarith


/-- One linear source order supplies both the amplitude-ratio and Gaussian-moment
budgets. The source order is chosen before the extraction order. -/
lemma linear_source_budget (B c : ℝ) (hB : 0 < B) (hc : 0 < c) :
    ∃ κ H : ℝ, 0 < κ ∧ κ ≤ c ∧ 0 < H ∧ ∀ h : ℝ, H ≤ h →
      let J := ⌊κ * h⌋₊
      B * ((J : ℝ) + 1) / h ≤ 1 / 2 ∧ 8 * ((J : ℝ) + 1) ≤ h := by
  let κ : ℝ := min c (1 / (16 * (B + 1)))
  have hκ : 0 < κ := lt_min hc (by positivity)
  have hcap : 16 * (B + 1) * κ ≤ 1 := by
    have he := (le_div_iff₀ (by positivity : 0 < 16 * (B + 1))).mp
      (min_le_right c (1 / (16 * (B + 1))))
    dsimp [κ]
    nlinarith
  have hsmall : 16 * κ ≤ 1 := by nlinarith [mul_pos hB hκ]
  have hBsmall : 4 * B * κ ≤ 1 := by nlinarith
  let H : ℝ := max 1 κ⁻¹
  have hH : 0 < H := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨κ, H, hκ, min_le_left _ _, hH, ?_⟩
  intro h hhH
  have hh : 0 < h := hH.trans_le hhH
  have ht : 1 ≤ κ * h := by
    have he := mul_le_mul_of_nonneg_left ((le_max_right 1 κ⁻¹).trans hhH) hκ.le
    rw [mul_inv_cancel₀ hκ.ne'] at he
    exact he
  let J : ℕ := ⌊κ * h⌋₊
  have hJ : (J : ℝ) + 1 ≤ 2 * κ * h := by
    have he := Nat.floor_le (mul_nonneg hκ.le hh.le)
    change (J : ℝ) ≤ κ * h at he
    linarith
  constructor
  · apply (div_le_iff₀ hh).mpr
    have h₁ := mul_le_mul_of_nonneg_left hJ hB.le
    have h₂ := mul_le_mul_of_nonneg_right hBsmall hh.le
    nlinarith
  · have h₁ := mul_le_mul_of_nonneg_left hJ (by norm_num : (0 : ℝ) ≤ 8)
    have h₂ := mul_le_mul_of_nonneg_right hsmall hh.le
    nlinarith

/-- A geometric factor from extending growing Taylor polynomials is absorbed
by a genuine linear-scale spatial exponential on a sufficiently small linear
order window. The harmless D squared prefactor is retained exactly. -/
lemma linear_order_exponential_absorption (D b : ℝ) (hD : 1 ≤ D) (hb : 0 < b) :
    ∃ c : ℝ, 0 < c ∧ ∀ h : ℝ, 0 ≤ h → ∀ K : ℕ, (K : ℝ) ≤ c * h →
      D ^ (2 * (K + 1)) * Real.exp (-b * h) ≤
        D ^ 2 * Real.exp (-(b / 2) * h) := by
  have hDp : 0 < D := zero_lt_one.trans_le hD
  have hlog : 0 ≤ Real.log D := Real.log_nonneg hD
  let c : ℝ := b / (4 * (Real.log D + 1))
  have hc : 0 < c := by dsimp [c]; positivity
  have hcap : 4 * c * (Real.log D + 1) = b := by dsimp [c]; field_simp
  refine ⟨c, hc, ?_⟩
  intro h hh K hK
  have hk := mul_le_mul_of_nonneg_right hK (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hlog)
  have he := congrArg (fun x : ℝ => x * h) hcap
  have hch : 0 ≤ c * h := mul_nonneg hc.le hh
  have hrate : 2 * (K : ℝ) * Real.log D ≤ (b / 2) * h := by nlinarith
  have hexp (n : ℕ) : D ^ n = Real.exp ((n : ℝ) * Real.log D) := by
    rw [Real.exp_nat_mul, Real.exp_log hDp]
  rw [hexp (2 * (K + 1)), hexp 2, ← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  push_cast
  nlinarith


/-- The actual v5 fixed-marking order weight has a single-factorial bound;
no squared degree weight or second factorial is introduced. -/
lemma fixed_marking_order_factorial_bound (p M : ℝ) (hp : 0 ≤ p) (hM : 0 ≤ M)
    (L : ℕ) (hL : 1 ≤ L) :
    (p + M * L) ^ L ≤ ((p + M) * Real.exp 1) ^ L * (L.factorial : ℝ) := by
  have hLr : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hbase : p + M * L ≤ (p + M) * L := by nlinarith
  calc
    _ ≤ ((p + M) * L) ^ L := pow_le_pow_left₀ (by positivity) hbase L
    _ = (p + M) ^ L * (L : ℝ) ^ L := mul_pow _ _ _
    _ ≤ (p + M) ^ L * ((Real.exp 1) ^ L * (L.factorial : ℝ)) :=
      mul_le_mul_of_nonneg_left (WP.Analysis.order_pow_le_exp_factorial L) (by positivity)
    _ = _ := by rw [mul_pow]; ring

end WP.Analysis.V5
