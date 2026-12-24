import Papers.WP.Proof.Statements.KernelCalculus

/-! Finite arithmetic for Zograf's explicit two-correlator differences.
The definition below is formula (7), arXiv:2012.03268, with the residue-2
case indexed by `j+1`. Identification with PsiTheory is a separate obligation.
The upper bound uses the three-term block grouping rather than the stronger
DGZZ two-sided estimates. -/
noncomputable section
namespace WP
open scoped BigOperators

/-- Zograf's factorial difference expression, on natural indices. -/
def zografDifference (g k : ℕ) : ℝ :=
  (oddFactorial (3*g-k-2) : ℝ) / (oddFactorial (3*g-1) : ℝ) *
    if k % 3 = 0 then
      -2 * (oddFactorial (3*(k/3)) : ℝ) * ((g-1).factorial : ℝ) /
        (((k/3).factorial : ℝ) * ((g-1-k/3).factorial : ℝ))
    else if k % 3 = 1 then
      2 * (oddFactorial (3*(k/3)+1) : ℝ) * ((g-1).factorial : ℝ) /
        (((k/3).factorial : ℝ) * ((g-1-k/3).factorial : ℝ))
    else
      (oddFactorial (3*(k/3)+2) : ℝ) * ((g-1).factorial : ℝ) *
        ((g : ℝ) - 2*((k/3 : ℕ) + 1)) /
        (((k/3+1).factorial : ℝ) * ((g-k/3-1).factorial : ℝ))

/-- A common nonnegative scale for three consecutive difference terms. -/
def zografBlockScale (g j : ℕ) : ℝ :=
  (oddFactorial (3*j) : ℝ) * ((g-1).factorial : ℝ) *
      (oddFactorial (3*g-3*j-4) : ℝ) /
    ((j.factorial : ℝ) * ((g-j-1).factorial : ℝ) *
      (oddFactorial (3*g-1) : ℝ))

lemma zografBlockScale_nonneg (g j : ℕ) : 0 ≤ zografBlockScale g j := by
  unfold zografBlockScale
  positivity

lemma zografDifference_three_mul_nonpos (g j : ℕ) : zografDifference g (3*j) ≤ 0 := by
  simp only [zografDifference, Nat.mul_mod_right, ite_true]
  apply mul_nonpos_of_nonneg_of_nonpos
  · positivity
  · apply div_nonpos_of_nonpos_of_nonneg
    · have : 0 ≤ (oddFactorial (3*j) : ℝ) * ((g-1).factorial : ℝ) := by positivity
      nlinarith
    · positivity

lemma zografDifference_block (g j : ℕ) (hg : 2*j+2 ≤ g) :
    zografDifference g (3*j) =
      -2*(6*(g:ℝ)-6*j-3)*(6*g-6*j-5)*zografBlockScale g j ∧
    zografDifference g (3*j+1) =
      2*(6*(j:ℝ)+3)*(6*g-6*j-5)*zografBlockScale g j ∧
    zografDifference g (3*j+2) =
      (6*(j:ℝ)+3)*(6*j+5)*((g:ℝ)-2*j-2)/(j+1)*zografBlockScale g j := by
  let m := 3*g-3*j-4
  have hmnat : m+3*j+4 = 3*g := by dsimp [m]; omega
  have hmreal : (m:ℝ) = 3*(g:ℝ)-3*j-4 := by
    have : (m:ℝ)+3*(j:ℝ)+4 = 3*(g:ℝ) := by exact_mod_cast hmnat
    linarith
  have hfac : g-1-j = g-j-1 := by omega
  have hidx₀ : 3*g-3*j-2 = m+1+1 := by dsimp [m]; omega
  have hidx₁ : 3*g-(3*j+1)-2 = m+1 := by dsimp [m]; omega
  have hidx₂ : 3*g-(3*j+2)-2 = m := by dsimp [m]; omega
  have hmod₀ : (3*j)%3 = 0 := by omega
  have hmod₁ : (3*j+1)%3 = 1 := by omega
  have hmod₂ : (3*j+2)%3 = 2 := by omega
  have hdiv₀ : (3*j)/3 = j := by omega
  have hdiv₁ : (3*j+1)/3 = j := by omega
  have hdiv₂ : (3*j+2)/3 = j := by omega
  have hf₀ : (j.factorial:ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
  have hf₁ : ((g-j-1).factorial:ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (g-j-1)
  have ho : (oddFactorial (3*g-1):ℝ) ≠ 0 := by exact_mod_cast oddFactorial_ne_zero (3*g-1)
  have hj : (j:ℝ)+1 ≠ 0 := by positivity
  dsimp [zografBlockScale]
  change _ = _ ∧ _ = _ ∧ _ = _
  refine ⟨?_, ?_, ?_⟩
  · simp only [zografDifference, hmod₀, hdiv₀, ite_true, hfac, hidx₀]
    rw [oddFactorial_succ, oddFactorial_succ]
    push_cast
    rw [hmreal]
    change _ = -2*(6*(g:ℝ)-6*j-3)*(6*g-6*j-5)*
      ((oddFactorial (3*j):ℝ)*((g-1).factorial:ℝ)*(oddFactorial m:ℝ)/
      ((j.factorial:ℝ)*((g-j-1).factorial:ℝ)*(oddFactorial (3*g-1):ℝ)))
    field_simp
    ring
  · simp only [zografDifference, hmod₁, hdiv₁, ite_false, ite_true, hfac, hidx₁,
      show ¬ (1:ℕ)=0 by decide]
    rw [oddFactorial_succ, oddFactorial_succ]
    push_cast
    rw [hmreal]
    change _ = 2*(6*(j:ℝ)+3)*(6*g-6*j-5)*
      ((oddFactorial (3*j):ℝ)*((g-1).factorial:ℝ)*(oddFactorial m:ℝ)/
      ((j.factorial:ℝ)*((g-j-1).factorial:ℝ)*(oddFactorial (3*g-1):ℝ)))
    field_simp
    ring
  · simp only [zografDifference, hmod₂, hdiv₂, hidx₂,
      show ¬ (2:ℕ)=0 by decide, show ¬ (2:ℕ)=1 by decide, ite_false]
    rw [show 3*j+2 = (3*j+1)+1 by omega, oddFactorial_succ, oddFactorial_succ,
      Nat.factorial_succ]
    push_cast
    change _ = (6*(j:ℝ)+3)*(6*j+5)*((g:ℝ)-2*j-2)/(j+1)*
      ((oddFactorial (3*j):ℝ)*((g-1).factorial:ℝ)*(oddFactorial m:ℝ)/
      ((j.factorial:ℝ)*((g-j-1).factorial:ℝ)*(oddFactorial (3*g-1):ℝ)))
    field_simp
    ring

/-- A local three-prefix condition gives a nonpositive finite sum. -/
lemma sum_range_nonpos_of_three_prefixes (b : ℕ → ℝ) (N : ℕ)
    (h₁ : ∀ j, 3*j+1 ≤ N → b (3*j) ≤ 0)
    (h₂ : ∀ j, 3*j+2 ≤ N → b (3*j) + b (3*j+1) ≤ 0)
    (h₃ : ∀ j, 3*j+3 ≤ N → b (3*j) + b (3*j+1) + b (3*j+2) ≤ 0) :
    ∑ k ∈ Finset.range N, b k ≤ 0 := by
  have hblock : ∀ j, 3*j ≤ N → ∑ k ∈ Finset.range (3*j), b k ≤ 0 := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
        intro hj
        have hi := ih (by omega)
        have hb := h₃ j (by omega)
        rw [show 3*(j+1) = 3*j+3 by omega, Finset.sum_range_add]
        simpa [Finset.sum_range_succ, add_assoc] using add_nonpos hi hb
  have hq := hblock (N/3) (by omega)
  have hr : N%3 < 3 := Nat.mod_lt _ (by decide)
  have he : N = 3*(N/3)+N%3 := by omega
  interval_cases r : N%3
  · rw [he]
    simpa only [Nat.add_zero] using hq
  · have hp := h₁ (N/3) (by omega)
    rw [he, Finset.sum_range_succ]
    exact add_nonpos hq hp
  · have hp := h₂ (N/3) (by omega)
    rw [he, show 3*(N/3)+2 = (3*(N/3)+1)+1 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ]
    linarith

/-- The numerator of a full three-term block has manifestly negative
coefficients after the substitution `g = 2*j+2+u`. -/
lemma zograf_block_polynomial_nonpos (g j : ℝ) (hj : 0 ≤ j) (hg : 2*j+2 ≤ g) :
    -2*(6*g-6*j-3)*(6*g-6*j-5) + 2*(6*j+3)*(6*g-6*j-5) +
      (6*j+3)*(6*j+5)*(g-2*j-2)/(j+1) ≤ 0 := by
  have hu : 0 ≤ g-2*j-2 := by linarith
  have hjp : 0 < j+1 := by linarith
  have he : -2*(6*g-6*j-3)*(6*g-6*j-5) + 2*(6*j+3)*(6*g-6*j-5) +
      (6*j+3)*(6*j+5)*(g-2*j-2)/(j+1) =
      -(12*(j+1)*(6*j+7) + (36*j^2+180*j+141)*(g-2*j-2) +
        72*(j+1)*(g-2*j-2)^2)/(j+1) := by
    field_simp
    ring
  rw [he]
  apply div_nonpos_of_nonpos_of_nonneg
  · apply neg_nonpos.mpr
    positivity
  · exact hjp.le

lemma zografDifference_two_prefix_nonpos (g j : ℕ) (hg : 2*j+2 ≤ g) :
    zografDifference g (3*j) + zografDifference g (3*j+1) ≤ 0 := by
  have hgr : 2*(j:ℝ)+2 ≤ (g:ℝ) := by exact_mod_cast hg
  have hj : 0 ≤ (j:ℝ) := Nat.cast_nonneg _
  have h₁ : 0 ≤ (g:ℝ)-2*j-1 := by linarith
  have h₂ : 0 ≤ 6*(g:ℝ)-6*j-5 := by linarith
  rw [(zografDifference_block g j hg).1, (zografDifference_block g j hg).2.1]
  calc
    _ = -(12*((g:ℝ)-2*j-1)*(6*g-6*j-5))*zografBlockScale g j := by ring
    _ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity))
      (zografBlockScale_nonneg g j)

lemma zografDifference_three_prefix_nonpos (g j : ℕ) (hg : 2*j+2 ≤ g) :
    zografDifference g (3*j) + zografDifference g (3*j+1) +
      zografDifference g (3*j+2) ≤ 0 := by
  rw [(zografDifference_block g j hg).1, (zografDifference_block g j hg).2.1,
    (zografDifference_block g j hg).2.2]
  calc
    _ = (-2*(6*(g:ℝ)-6*j-3)*(6*g-6*j-5) + 2*(6*(j:ℝ)+3)*(6*g-6*j-5) +
      (6*(j:ℝ)+3)*(6*j+5)*((g:ℝ)-2*j-2)/(j+1))*zografBlockScale g j := by ring
    _ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg
      (zograf_block_polynomial_nonpos _ _ (Nat.cast_nonneg _) (by exact_mod_cast hg))
      (zografBlockScale_nonneg g j)

/-- All finite prefixes in the first half of the actual factorial difference
row are nonpositive. This includes `g=1`, with no genus enumeration. -/
theorem zografDifference_sum_nonpos (g k : ℕ) (hg : 1 ≤ g) (hk : 2*k ≤ 3*g-1) :
    ∑ i ∈ Finset.range k, zografDifference g i ≤ 0 := by
  apply sum_range_nonpos_of_three_prefixes
  · intro j _
    exact zografDifference_three_mul_nonpos g j
  · intro j hj
    exact zografDifference_two_prefix_nonpos g j (by omega)
  · intro j hj
    exact zografDifference_three_prefix_nonpos g j (by omega)

/-- The explicit normalized two-correlator candidate, before identification
with the numerical intersection-number interface. -/
def zografTwoPointCandidate (g k : ℕ) : ℝ :=
  1 + ∑ i ∈ Finset.range k, zografDifference g i

lemma zografTwoPointCandidate_zero (g : ℕ) : zografTwoPointCandidate g 0 = 1 := by
  simp [zografTwoPointCandidate]

lemma zografTwoPointCandidate_succ (g k : ℕ) :
    zografTwoPointCandidate g (k+1) = zografTwoPointCandidate g k + zografDifference g k := by
  simp [zografTwoPointCandidate, Finset.sum_range_succ, add_assoc]

/-- The explicit candidate has the desired upper bound on the half interval. -/
theorem zografTwoPointCandidate_le_one (g k : ℕ) (hg : 1 ≤ g) (hk : 2*k ≤ 3*g-1) :
    zografTwoPointCandidate g k ≤ 1 := by
  unfold zografTwoPointCandidate
  linarith [zografDifference_sum_nonpos g k hg hk]

end WP

