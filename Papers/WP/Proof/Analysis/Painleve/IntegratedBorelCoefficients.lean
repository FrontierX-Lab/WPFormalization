import Papers.WP.Proof.Analysis.Painleve.Borel.NativeBorelCoefficients

/-! Factorial-weighted actual Borel coefficients, their parity, and their
triangular rational recursion. No analytic expansion or coefficient match is assumed. -/
noncomputable section
namespace WP.Analysis.PainleveBorel

def integratedCoefficient (n : ℕ) : ℚ := coefficient n * (n.factorial : ℚ)

lemma integratedCoefficient_zero : integratedCoefficient 0 = 0 := by
  simp [integratedCoefficient]

lemma integratedCoefficient_one : integratedCoefficient 1 = 0 := by
  simp [integratedCoefficient, coefficient_initial.1]

lemma integratedCoefficient_three : integratedCoefficient 3 = -392/625 := by
  norm_num [integratedCoefficient, coefficient_initial.2.2]

/-- The true factorial factors cancel the Borel beta weights exactly. -/
lemma integratedCoefficient_recursion (n : ℕ) :
    integratedCoefficient (n+1) = (n : ℚ)^2 * integratedCoefficient (n-1) -
      (1/2 : ℚ) * ∑ j ∈ Finset.range (n+1),
        integratedCoefficient j * integratedCoefficient (n-j) -
      if n = 2 then 392/625 else 0 := by
  have hf : ((n+1).factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have hl : ((n : ℚ)/(n+1)*coefficient (n-1))*((n+1).factorial : ℚ) =
      (n : ℚ)^2*integratedCoefficient (n-1) := by
    cases n with
    | zero => norm_num
    | succ n =>
      simp only [Nat.add_sub_cancel, integratedCoefficient, Nat.factorial_succ, Nat.cast_mul,
        Nat.cast_add, Nat.cast_one]
      field_simp
  have hs : ((1/2 : ℚ) * ∑ j ∈ Finset.range (n+1),
      coefficient j*coefficient (n-j)*betaWeight n j)*((n+1).factorial : ℚ) =
      (1/2 : ℚ)*∑ j ∈ Finset.range (n+1),
        integratedCoefficient j*integratedCoefficient (n-j) := by
    rw [mul_assoc, Finset.sum_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    unfold betaWeight integratedCoefficient
    field_simp
  have he : (if n = 2 then 196/1875 else 0 : ℚ)*((n+1).factorial : ℚ) =
      if n = 2 then 392/625 else 0 := by
    split_ifs with h
    · subst n; norm_num
    · simp
  change coefficient (n+1)*((n+1).factorial : ℚ) = _
  rw [coefficient_recursion, coefficientStep, sub_mul, sub_mul, hl, hs, he]

lemma integratedCoefficient_unique (u : ℕ → ℚ) (h0 : u 0 = 0)
    (hrec : ∀ n, u (n + 1) = (n : ℚ) ^ 2 * u (n - 1) -
      (1 / 2 : ℚ) * ∑ j ∈ Finset.range (n + 1), u j * u (n - j) -
      if n = 2 then 392 / 625 else 0) : u = integratedCoefficient := by
  funext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simpa only [integratedCoefficient_zero] using h0
    | succ n =>
      rw [hrec, integratedCoefficient_recursion, ih (n-1) (by omega)]
      congr 2
      congr 1
      apply Finset.sum_congr rfl
      intro j hj
      have hjn := Finset.mem_range.mp hj
      rw [ih j (by omega), ih (n-j) (by omega)]

lemma integratedCoefficient_even (n : ℕ) (hn : n % 2 = 0) : integratedCoefficient n = 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => exact integratedCoefficient_zero
    | succ n =>
      have hn1 : (n-1) % 2 = 0 := by omega
      have hn2 : n ≠ 2 := by omega
      have hs : (∑ j ∈ Finset.range (n+1),
          integratedCoefficient j*integratedCoefficient (n-j)) = 0 := by
        apply Finset.sum_eq_zero
        intro j hj
        have hjn := Finset.mem_range.mp hj
        by_cases hj2 : j % 2 = 0
        · rw [ih j (by omega) hj2, zero_mul]
        · rw [ih (n-j) (by omega) (by omega), mul_zero]
      rw [integratedCoefficient_recursion, ih (n-1) (by omega) hn1, hs, ite_eq_right hn2]
      ring

lemma coefficient_even (n : ℕ) (hn : n % 2 = 0) : coefficient n = 0 := by
  have h := integratedCoefficient_even n hn
  unfold integratedCoefficient at h
  exact (mul_eq_zero.mp h).resolve_right (by exact_mod_cast Nat.factorial_ne_zero n)

/-- Reindexing the actual convolution keeps precisely its odd coefficients. -/
lemma odd_convolution_sum (f : ℕ → ℚ) (hf : ∀ n, n % 2 = 0 → f n = 0) (g : ℕ) :
    (∑ j ∈ Finset.range (2*g+1), f j*f (2*g-j)) =
      ∑ i ∈ Finset.Icc 1 g, f (2*i-1)*f (2*(g+1-i)-1) := by
  classical
  calc
    _ = ∑ j ∈ (Finset.range (2*g+1)).filter (fun j => j % 2 = 1), f j*f (2*g-j) := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro j hj hn
      have hj2 : j % 2 = 0 := by
        have hn' : ¬j % 2 = 1 := by
          intro h; exact hn (Finset.mem_filter.mpr ⟨hj,h⟩)
        omega
      rw [hf j hj2, zero_mul]
    _ = _ := by
      apply Finset.sum_bij (fun j _ => (j+1)/2)
      · intro j hj
        obtain ⟨hj,hj2⟩ := Finset.mem_filter.mp hj
        have hjn := Finset.mem_range.mp hj
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro j hj k hk h
        obtain ⟨hj,hj2⟩ := Finset.mem_filter.mp hj
        obtain ⟨hk,hk2⟩ := Finset.mem_filter.mp hk
        omega
      · intro i hi
        obtain ⟨hi1,hig⟩ := Finset.mem_Icc.mp hi
        refine ⟨2*i-1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩, by omega⟩
      · intro j hj
        obtain ⟨hj,hj2⟩ := Finset.mem_filter.mp hj
        have hjn := Finset.mem_range.mp hj
        rw [show 2*((j+1)/2)-1 = j by omega,
          show 2*(g+1-(j+1)/2)-1 = 2*g-j by omega]

def nativeOddCoefficient (g : ℕ) : ℚ := integratedCoefficient (2*g-1)

lemma nativeOddCoefficient_zero : nativeOddCoefficient 0 = 0 := integratedCoefficient_zero
lemma nativeOddCoefficient_one : nativeOddCoefficient 1 = 0 := integratedCoefficient_one
lemma nativeOddCoefficient_two : nativeOddCoefficient 2 = -392/625 := integratedCoefficient_three

lemma nativeOddCoefficient_recursion (g : ℕ) :
    nativeOddCoefficient (g+1) = 4*(g : ℚ)^2*nativeOddCoefficient g -
      (1/2 : ℚ)*∑ i ∈ Finset.Icc 1 g, nativeOddCoefficient i*nativeOddCoefficient (g+1-i) -
      if g = 1 then 392/625 else 0 := by
  have h := integratedCoefficient_recursion (2*g)
  rw [odd_convolution_sum integratedCoefficient integratedCoefficient_even g] at h
  unfold nativeOddCoefficient
  rw [show 2*(g+1)-1 = 2*g+1 by omega, h]
  push_cast
  simp only [show 2*g = 2 ↔ g = 1 by omega]
  ring

lemma nativeOddCoefficient_unique (u : ℕ → ℚ) (h0 : u 0 = 0)
    (hrec : ∀ g, u (g + 1) = 4 * (g : ℚ) ^ 2 * u g -
      (1 / 2 : ℚ) * ∑ i ∈ Finset.Icc 1 g, u i * u (g + 1 - i) -
      if g = 1 then 392 / 625 else 0) : u = nativeOddCoefficient := by
  funext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simpa only [nativeOddCoefficient_zero] using h0
    | succ n =>
      rw [hrec, nativeOddCoefficient_recursion, ih n (by omega)]
      congr 2
      congr 1
      apply Finset.sum_congr rfl
      intro i hi
      obtain ⟨hi1,hin⟩ := Finset.mem_Icc.mp hi
      rw [ih i (by omega), ih (n+1-i) (by omega)]

end WP.Analysis.PainleveBorel
