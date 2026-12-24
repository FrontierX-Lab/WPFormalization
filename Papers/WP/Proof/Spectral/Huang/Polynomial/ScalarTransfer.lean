import Mathlib

/-! Finite real-algebra part of v5 Appendix H's polynomial transfer.

This file proves only the scalar finite-sum implication. It assumes no
spectral/statistical conclusion. It does not assert that the still-unproved
actual Huang canonical functionals satisfy the coefficient hypotheses.

Source: Huang v1 Lemma6.7 and Proposition6.9 proof, especially (6.51),
and v5 appH, rev:lem-huang-transfer. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.PolynomialTransferProof
open Finset Polynomial

/-- The retained corrections start at order three. The geometric ratio is
exactly s*A/g; the leading factor is exactly s^3*A^3/g^2. -/
theorem retained_tail_range (Q : ℕ) (g s A Z : ℝ)
    (hg : 0 < g) (hs : 0 ≤ s) (hA : 0 ≤ A) (hZ : 0 ≤ Z)
    (hratio : s * A / g ≤ 1 / 2) (c : ℕ → ℝ)
    (hc : ∀ j ∈ range (Q - 1),
      |c (j + 3)| ≤ s ^ (j + 3) * A ^ (j + 3) * Z) :
    (∑ j ∈ range (Q - 1), |c (j + 3)| / g ^ (j + 2)) ≤
      2 * s ^ 3 * A ^ 3 / g ^ 2 * Z := by
  have hbase : 0 ≤ s ^ 3 * A ^ 3 / g ^ 2 * Z := by positivity
  have hterm : ∀ j ∈ range (Q - 1),
      |c (j + 3)| / g ^ (j + 2) ≤
        (s ^ 3 * A ^ 3 / g ^ 2 * Z) * (1 / 2 : ℝ) ^ j := by
    intro j hj
    calc
      _ ≤ (s ^ (j + 3) * A ^ (j + 3) * Z) / g ^ (j + 2) :=
        div_le_div_of_nonneg_right (hc j hj) (by positivity)
      _ = (s ^ 3 * A ^ 3 / g ^ 2 * Z) * (s * A / g) ^ j := by
        simp only [pow_add, div_pow, mul_pow]
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hratio j) hbase
  calc
    _ ≤ ∑ j ∈ range (Q - 1),
        (s ^ 3 * A ^ 3 / g ^ 2 * Z) * (1 / 2 : ℝ) ^ j := sum_le_sum hterm
    _ = (s ^ 3 * A ^ 3 / g ^ 2 * Z) *
        ∑ j ∈ range (Q - 1), (1 / 2 : ℝ) ^ j := by rw [mul_sum]
    _ ≤ (s ^ 3 * A ^ 3 / g ^ 2 * Z) * 2 :=
      mul_le_mul_of_nonneg_left (sum_geometric_two_le (Q - 1)) hbase
    _ = _ := by ring

/-- The same bound with precisely the source's indices 3 <= i <= Q+1. -/
theorem retained_tail_Icc (Q : ℕ) (g s A Z : ℝ)
    (hg : 0 < g) (hs : 0 ≤ s) (hA : 0 ≤ A) (hZ : 0 ≤ Z)
    (hratio : s * A / g ≤ 1 / 2) (c : ℕ → ℝ)
    (hc : ∀ i ∈ Icc 3 (Q + 1), |c i| ≤ s ^ i * A ^ i * Z) :
    (∑ i ∈ Icc 3 (Q + 1), |c i| / g ^ (i - 1)) ≤
      2 * s ^ 3 * A ^ 3 / g ^ 2 * Z := by
  have heq : (∑ i ∈ Icc 3 (Q + 1), |c i| / g ^ (i - 1)) =
      ∑ j ∈ range (Q - 1), |c (j + 3)| / g ^ (j + 2) := by
    symm
    apply sum_bij (fun j _ => j + 3)
    · intro j hj
      simp only [mem_range] at hj
      simp only [mem_Icc]
      omega
    · intro j hj k hk h
      omega
    · intro i hi
      simp only [mem_Icc] at hi
      refine ⟨i - 3, ?_, ?_⟩
      · simp only [mem_range]
        omega
      · omega
    · intro j hj
      congr 2
  rw [heq]
  apply retained_tail_range Q g s A Z hg hs hA hZ hratio c
  intro j hj
  apply hc
  simp only [mem_range] at hj
  simp only [mem_Icc]
  omega

/-- Exact source-domain specialization: A_Q=(3*C0*Q)^D0. No further
threshold, restriction on n, or asymptotic envelope is inserted. -/
theorem source_retained_tail (g n Q C₀ D₀ : ℕ) (Z : ℝ)
    (hg : 3 ≤ g) (hZ : 0 ≤ Z)
    (hratio : (n + 1 : ℝ) * (((3 * C₀ * Q : ℕ) : ℝ) ^ D₀) / g ≤ 1 / 2)
    (c : ℕ → ℝ)
    (hc : ∀ i ∈ Icc 3 (Q + 1),
      |c i| ≤ (n + 1 : ℝ) ^ i * ((((3 * C₀ * Q : ℕ) : ℝ) ^ D₀) ^ i) * Z) :
    (∑ i ∈ Icc 3 (Q + 1), |c i| / (g : ℝ) ^ (i - 1)) ≤
      2 * (n + 1 : ℝ) ^ 3 * ((((3 * C₀ * Q : ℕ) : ℝ) ^ D₀) ^ 3) /
        (g : ℝ) ^ 2 * Z := by
  apply retained_tail_Icc Q (g : ℝ) (n + 1 : ℝ)
    (((3 * C₀ * Q : ℕ) : ℝ) ^ D₀) Z
  · exact_mod_cast (show 0 < g by omega)
  · positivity
  · positivity
  · exact hZ
  · exact hratio
  · exact hc

/-- Finite monomial expansion, with the zero coefficient omitted literally. -/
lemma polynomial_as_sum_Icc (p : Polynomial ℝ) (Q : ℕ)
    (hdeg : p.natDegree ≤ Q) (hzero : p.coeff 0 = 0) :
    p = ∑ j ∈ Icc 1 Q, p.coeff j • (Polynomial.X ^ j) := by
  calc
    p = ∑ j ∈ range (Q + 1), p.coeff j • (Polynomial.X ^ j) := by
      simpa only [Polynomial.smul_eq_C_mul] using
        p.as_sum_range_C_mul_X_pow' (show p.natDegree < Q + 1 by omega)
    _ = _ := by
      symm
      apply sum_subset
      · intro j hj
        simp only [mem_Icc] at hj
        simp only [mem_range]
        omega
      · intro j hj hjnot
        have hj0 : j = 0 := by
          simp only [mem_Icc, mem_range] at hj hjnot
          omega
        simp [hj0, hzero]

/-- Extending a monomial error to a polynomial uses only genuine linearity
and the absolute monomial-coefficient sum. No aggregate error is assumed. -/
theorem linear_monomial_error (F : Polynomial ℝ →ₗ[ℝ] ℝ)
    (p : Polynomial ℝ) (Q : ℕ) (δ K Z : ℝ)
    (hdeg : p.natDegree ≤ Q) (hzero : p.coeff 0 = 0) (hδ : 0 ≤ δ)
    (hcoeff : (∑ j ∈ Icc 1 Q, |p.coeff j|) ≤ K * Z)
    (hmono : ∀ j ∈ Icc 1 Q, |F (Polynomial.X ^ j)| ≤ δ) :
    |F p| ≤ K * δ * Z := by
  have heval : F p = ∑ j ∈ Icc 1 Q, p.coeff j * F (Polynomial.X ^ j) := by
    conv_lhs => rw [polynomial_as_sum_Icc p Q hdeg hzero]
    simp only [map_sum, map_smul, smul_eq_mul]
  rw [heval]
  calc
    _ ≤ ∑ j ∈ Icc 1 Q, |p.coeff j * F (Polynomial.X ^ j)| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Icc 1 Q, |p.coeff j| * δ := by
      apply sum_le_sum
      intro j hj
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hmono j hj) (abs_nonneg _)
    _ = (∑ j ∈ Icc 1 Q, |p.coeff j|) * δ := by rw [sum_mul]
    _ ≤ (K * Z) * δ := mul_le_mul_of_nonneg_right hcoeff hδ
    _ = _ := by ring

/-- Complete finite linear-functional implication underlying the source
polynomial transfer. The normal monomial errors and coefficient majorants
are explicit; no polynomial remainder bound is a premise.

Instantiating F and omega with the actual orbital/canonical functionals is
still a separate obligation. This theorem supplies no statistical model. -/
theorem finite_polynomial_transfer
    (F : Polynomial ℝ →ₗ[ℝ] ℝ) (ω : ℕ → Polynomial ℝ →ₗ[ℝ] ℝ)
    (p : Polynomial ℝ) (Q : ℕ) (g s A Z E : ℝ)
    (hQ : 1 ≤ Q) (hg : 0 < g) (hs : 0 ≤ s) (hA : 0 ≤ A)
    (hZ : 0 ≤ Z) (hE : 0 ≤ E)
    (hdeg : p.natDegree ≤ Q) (hzero : p.coeff 0 = 0)
    (hratio : s * A / g ≤ 1 / 2)
    (hcoeff : (∑ j ∈ Icc 1 Q, |p.coeff j|) ≤ 7 ^ Q * Z)
    (hcanonical : ∀ i ∈ Icc 3 (Q + 1), |ω i p| ≤ s ^ i * A ^ i * Z)
    (hmono : ∀ j ∈ Icc 1 Q,
      |F (Polynomial.X ^ j) - ∑ i ∈ Icc 1 (Q + 1),
        ω i (Polynomial.X ^ j) / g ^ (i - 1)| ≤ g * E) :
    |F p - ω 1 p - ω 2 p / g| ≤
      (2 * s ^ 3 * A ^ 3 / g ^ 2 + 7 ^ Q * g * E) * Z := by
  let Δ : Polynomial ℝ →ₗ[ℝ] ℝ :=
    F - ∑ i ∈ Icc 1 (Q + 1), (g ^ (i - 1))⁻¹ • ω i
  have hΔ (q : Polynomial ℝ) :
      Δ q = F q - ∑ i ∈ Icc 1 (Q + 1), ω i q / g ^ (i - 1) := by
    simp [Δ, div_eq_mul_inv, mul_comm]
  have hterminal : |Δ p| ≤ 7 ^ Q * (g * E) * Z := by
    apply linear_monomial_error Δ p Q (g * E) (7 ^ Q) Z hdeg hzero
    · positivity
    · exact hcoeff
    · intro j hj
      rw [hΔ]
      exact hmono j hj
  have hsplit : (∑ i ∈ Icc 1 (Q + 1), ω i p / g ^ (i - 1)) =
      ω 1 p + ω 2 p / g + ∑ i ∈ Icc 3 (Q + 1), ω i p / g ^ (i - 1) := by
    have hsets : Icc 1 (Q + 1) = insert 1 (insert 2 (Icc 3 (Q + 1))) := by
      ext i
      simp only [mem_Icc, mem_insert]
      omega
    rw [hsets, sum_insert, sum_insert]
    · norm_num
      ring
    · simp only [mem_Icc, not_and]
      omega
    · simp only [mem_insert, mem_Icc, not_or, not_and]
      omega
  have hidentity : F p - ω 1 p - ω 2 p / g =
      Δ p + ∑ i ∈ Icc 3 (Q + 1), ω i p / g ^ (i - 1) := by
    rw [hΔ, hsplit]
    ring
  have hretained : |∑ i ∈ Icc 3 (Q + 1), ω i p / g ^ (i - 1)| ≤
      2 * s ^ 3 * A ^ 3 / g ^ 2 * Z := by
    calc
      _ ≤ ∑ i ∈ Icc 3 (Q + 1), |ω i p / g ^ (i - 1)| := abs_sum_le_sum_abs _ _
      _ = ∑ i ∈ Icc 3 (Q + 1), |ω i p| / g ^ (i - 1) := by
        apply sum_congr rfl
        intro i hi
        rw [abs_div, abs_of_pos (pow_pos hg _)]
      _ ≤ _ := retained_tail_Icc Q g s A Z hg hs hA hZ hratio (fun i => ω i p) hcanonical
  rw [hidentity]
  calc
    _ ≤ |Δ p| + |∑ i ∈ Icc 3 (Q + 1), ω i p / g ^ (i - 1)| := abs_add_le _ _
    _ ≤ 7 ^ Q * (g * E) * Z + 2 * s ^ 3 * A ^ 3 / g ^ 2 * Z :=
      add_le_add hterminal hretained
    _ = _ := by ring

/-- The published (Q+i)-dependent coefficient estimate specializes to the
same A_Q=(3*C0*Q)^D0 used in the source transfer. -/
lemma source_coefficient_majorant (n Q C₀ D₀ i : ℕ) (Z c : ℝ)
    (hQ : 1 ≤ Q) (hi : i ≤ Q + 1) (hZ : 0 ≤ Z)
    (hc : |c| ≤ (n + 1 : ℝ) ^ i *
      (((C₀ * (Q + i) : ℕ) : ℝ) ^ (D₀ * i)) * Z) :
    |c| ≤ (n + 1 : ℝ) ^ i *
      ((((3 * C₀ * Q : ℕ) : ℝ) ^ D₀) ^ i) * Z := by
  have hqi : Q + i ≤ 3 * Q := by omega
  have hbaseNat : C₀ * (Q + i) ≤ 3 * C₀ * Q := by nlinarith
  have hbase : ((C₀ * (Q + i) : ℕ) : ℝ) ≤ ((3 * C₀ * Q : ℕ) : ℝ) := by
    exact_mod_cast hbaseNat
  have hpowers := pow_le_pow_left₀ (by positivity :
    (0 : ℝ) ≤ ((C₀ * (Q + i) : ℕ) : ℝ)) hbase (D₀ * i)
  rw [← pow_mul]
  exact hc.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hpowers (by positivity)) hZ)

/-- Source-shaped scalar transfer, with the exact natural parameters and
published canonical coefficient bound. Only the geometric realization and
the actual functional/norm identifications remain outside this theorem. -/
theorem source_polynomial_transfer
    (F : Polynomial ℝ →ₗ[ℝ] ℝ) (ω : ℕ → Polynomial ℝ →ₗ[ℝ] ℝ)
    (g n Q C₀ D₀ : ℕ) (p : Polynomial ℝ) (Z E : ℝ)
    (hg : 3 ≤ g) (hQ : 1 ≤ Q) (hZ : 0 ≤ Z) (hE : 0 ≤ E)
    (hdeg : (Polynomial.X * p).natDegree ≤ Q)
    (hratio : (n + 1 : ℝ) * (((3 * C₀ * Q : ℕ) : ℝ) ^ D₀) / g ≤ 1 / 2)
    (hcoeff : (∑ j ∈ Icc 1 Q, |(Polynomial.X * p).coeff j|) ≤ 7 ^ Q * Z)
    (hcanonical : ∀ i ∈ Icc 3 (Q + 1),
      |ω i (Polynomial.X * p)| ≤ (n + 1 : ℝ) ^ i *
        (((C₀ * (Q + i) : ℕ) : ℝ) ^ (D₀ * i)) * Z)
    (hmono : ∀ j ∈ Icc 1 Q,
      |F (Polynomial.X ^ j) - ∑ i ∈ Icc 1 (Q + 1),
        ω i (Polynomial.X ^ j) / (g : ℝ) ^ (i - 1)| ≤ (g : ℝ) * E) :
    |F (Polynomial.X * p) - ω 1 (Polynomial.X * p) -
        ω 2 (Polynomial.X * p) / (g : ℝ)| ≤
      (2 * (n + 1 : ℝ) ^ 3 * ((((3 * C₀ * Q : ℕ) : ℝ) ^ D₀) ^ 3) /
        (g : ℝ) ^ 2 + (7 : ℝ) ^ Q * (g : ℝ) * E) * Z := by
  apply finite_polynomial_transfer F ω (Polynomial.X * p) Q (g : ℝ) (n + 1 : ℝ)
    (((3 * C₀ * Q : ℕ) : ℝ) ^ D₀) Z E hQ
  · exact_mod_cast (show 0 < g by omega)
  · positivity
  · positivity
  · exact hZ
  · exact hE
  · exact hdeg
  · simp
  · exact hratio
  · exact hcoeff
  · intro i hi
    exact source_coefficient_majorant n Q C₀ D₀ i Z _ hQ (mem_Icc.mp hi).2 hZ
      (hcanonical i hi)
  · exact hmono

end WP.V5.Spectral.PolynomialTransferProof
