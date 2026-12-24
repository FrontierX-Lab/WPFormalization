import Papers.WP.Proof.Intersection.TwoPointDifference

/-! Exact factorial recurrences for the Zograf difference candidate.
Negative signed index -1 is the boundary jump 1; indices below -1 are zero. -/
noncomputable section
namespace WP
open scoped BigOperators

def zografDifferenceSigned (g : ℕ) (k : ℤ) : ℝ :=
  if k = -1 then 1 else if 0 ≤ k then zografDifference g k.toNat else 0

@[simp] lemma zografDifferenceSigned_nat (g k : ℕ) :
    zografDifferenceSigned g (k:ℤ) = zografDifference g k := by
  simp [zografDifferenceSigned]

@[simp] lemma zografDifferenceSigned_neg_one (g : ℕ) :
    zografDifferenceSigned g (-1) = 1 := by simp [zografDifferenceSigned]

lemma zografDifferenceSigned_of_lt (g : ℕ) (k : ℤ) (hk : k < -1) :
    zografDifferenceSigned g k = 0 := by
  simp [zografDifferenceSigned, show k ≠ -1 by omega, show ¬0≤k by omega]

private lemma oddFactorial_real_ne_zero (n : ℕ) : (oddFactorial n : ℝ) ≠ 0 := by
  exact_mod_cast oddFactorial_ne_zero n

private lemma factorial_real_ne_zero (n : ℕ) : (n.factorial : ℝ) ≠ 0 := by
  exact_mod_cast Nat.factorial_ne_zero n

private lemma oddFactorial_cast_add_three (n : ℕ) :
    (oddFactorial (n+3) : ℝ) = (oddFactorial n : ℝ)*(2*n+3)*(2*n+5)*(2*n+7) := by
  rw [show n+3=(n+1+1)+1 by omega, oddFactorial_succ, oddFactorial_succ, oddFactorial_succ]
  push_cast
  ring

lemma zografDifference_block_of_le (g j : ℕ) (hg : j+2 ≤ g) :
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


lemma zografBlockScale_zero (g : ℕ) (hg : 2 ≤ g) :
    zografBlockScale g 0 = 1/((6*(g:ℝ)-1)*(6*g-3)*(6*g-5)) := by
  let m := 3*g-4
  have hmnat : m+4=3*g := by dsimp [m]; omega
  have hmreal : (m:ℝ)=3*(g:ℝ)-4 := by
    have : (m:ℝ)+4=3*(g:ℝ) := by exact_mod_cast hmnat
    linarith
  have hi : 3*g-1=m+3 := by dsimp [m]; omega
  unfold zografBlockScale
  simp only [Nat.mul_zero, Nat.sub_zero, Nat.factorial_zero,
    show oddFactorial 0=1 by norm_num [oddFactorial], Nat.cast_one, one_mul]
  rw [hi, oddFactorial_cast_add_three, hmreal]
  change ((g-1).factorial:ℝ)*(oddFactorial m:ℝ) /
      (((g-1).factorial:ℝ)*((oddFactorial m:ℝ)*(2*(3*(g:ℝ)-4)+3)*
      (2*(3*g-4)+5)*(2*(3*g-4)+7))) = _
  have hgr : (1:ℝ) ≤ (g:ℝ) := by exact_mod_cast (show 1 ≤ g by omega)
  field_simp (disch := first | positivity | exact oddFactorial_real_ne_zero _ | exact factorial_real_ne_zero _ | nlinarith)
  ring

lemma zografDifference_zero (g : ℕ) (hg : 1 ≤ g) :
    zografDifference g 0 = -2/(6*(g:ℝ)-1) := by
  have hi : 3*g-1=(3*g-2)+1 := by omega
  have hmreal : ((3*g-2:ℕ):ℝ)=3*(g:ℝ)-2 := by
    have : ((3*g-2:ℕ):ℝ)+2=3*(g:ℝ) := by exact_mod_cast (show 3*g-2+2=3*g by omega)
    linarith
  simp only [zografDifference, Nat.zero_mod, Nat.zero_div, Nat.mul_zero, Nat.sub_zero,
    ite_true, Nat.factorial_zero, show oddFactorial 0=1 by norm_num [oddFactorial],
    Nat.cast_one, mul_one, one_mul]
  rw [hi, oddFactorial_succ]
  push_cast
  rw [hmreal]
  have hgr : (1:ℝ) ≤ (g:ℝ) := by exact_mod_cast (show 1 ≤ g by omega)
  field_simp (disch := first | positivity | exact oddFactorial_real_ne_zero _ | exact factorial_real_ne_zero _ | nlinarith)
  ring

lemma zografDifference_one (g : ℕ) (hg : 1 ≤ g) :
    zografDifference g 1 = 6/((6*(g:ℝ)-1)*(6*g-3)) := by
  have hi : 3*g-1=(3*g-1-2)+1+1 := by omega
  have hmreal : ((3*g-1-2:ℕ):ℝ)=3*(g:ℝ)-3 := by
    have : ((3*g-1-2:ℕ):ℝ)+3=3*(g:ℝ) := by exact_mod_cast (show 3*g-1-2+3=3*g by omega)
    linarith
  simp only [zografDifference, Nat.reduceMod, Nat.reduceDiv, Nat.mul_zero, Nat.sub_zero,
    Nat.zero_add, ite_false, ite_true, Nat.factorial_zero,
    show oddFactorial 1=3 by norm_num [oddFactorial], Nat.cast_one, Nat.cast_ofNat,
    one_mul, show ¬(1:ℕ)=0 by decide]
  rw [hi, oddFactorial_succ, oddFactorial_succ]
  push_cast
  rw [hmreal]
  have hgr : (1:ℝ) ≤ (g:ℝ) := by exact_mod_cast (show 1 ≤ g by omega)
  field_simp (disch := first | positivity | exact oddFactorial_real_ne_zero _ | exact factorial_real_ne_zero _ | nlinarith)
  ring

lemma zografDifference_two (g : ℕ) (hg : 2 ≤ g) :
    zografDifference g 2 = 15*((g:ℝ)-2)/((6*g-1)*(6*g-3)*(6*g-5)) := by
  have h := (zografDifference_block_of_le g 0 (by omega)).2.2
  norm_num only [Nat.mul_zero, Nat.zero_add, Nat.cast_zero, mul_zero, zero_add, sub_zero,
    zero_mul, add_zero, div_one, mul_one] at h
  rw [h, zografBlockScale_zero g hg]
  ring

private lemma factorial_cast_pred (n : ℕ) (hn : 1 ≤ n) :
    (n.factorial : ℝ) = (n:ℝ)*((n-1).factorial:ℝ) := by
  exact_mod_cast (Nat.mul_factorial_pred (show n ≠ 0 by omega)).symm

private lemma oddFactorial_cast_sub_three (n : ℕ) (hn : 3 ≤ n) :
    (oddFactorial n : ℝ) = (oddFactorial (n-3):ℝ)*(2*(n:ℝ)+1)*(2*n-1)*(2*n-3) := by
  calc
    (oddFactorial n : ℝ) = (oddFactorial ((n-3)+3):ℝ) := by congr 2; omega
    _ = _ := by
      rw [oddFactorial_cast_add_three, Nat.cast_sub hn]
      push_cast
      ring

lemma zografBlockScale_genus_pred (g j : ℕ) (hg : j+3 ≤ g) :
    zografBlockScale (g-1) j = zografBlockScale g j *
      ((6*(g:ℝ)-1)*(6*g-3)*(6*g-5))*((g:ℝ)-j-1) /
      (((g:ℝ)-1)*(6*g-6*j-7)*(6*g-6*j-9)*(6*g-6*j-11)) := by
  have hgr : (j:ℝ)+3 ≤ (g:ℝ) := by exact_mod_cast hg
  have hjr : 0 ≤ (j:ℝ) := Nat.cast_nonneg _
  have hG := oddFactorial_cast_sub_three (3*g-1) (by omega)
  rw [show 3*g-1-3=3*(g-1)-1 by omega] at hG
  simp only [Nat.cast_sub (by omega : 1 ≤ 3*g), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at hG
  have hM := oddFactorial_cast_sub_three (3*g-3*j-4) (by omega)
  rw [show 3*g-3*j-4-3=3*(g-1)-3*j-4 by omega] at hM
  have hmr : ((3*g-3*j-4:ℕ):ℝ)=3*(g:ℝ)-3*j-4 := by
    have : ((3*g-3*j-4:ℕ):ℝ)+3*(j:ℝ)+4=3*(g:ℝ) := by
      exact_mod_cast (show 3*g-3*j-4+3*j+4=3*g by omega)
    linarith
  rw [hmr] at hM
  have hF := factorial_cast_pred (g-1) (by omega)
  rw [Nat.cast_sub (by omega : 1 ≤ g)] at hF
  norm_num only [Nat.cast_one] at hF
  have hJ := factorial_cast_pred (g-j-1) (by omega)
  have hjr' : ((g-j-1:ℕ):ℝ)=(g:ℝ)-j-1 := by
    have : ((g-j-1:ℕ):ℝ)+(j:ℝ)+1=(g:ℝ) := by exact_mod_cast (show g-j-1+j+1=g by omega)
    linarith
  rw [hjr'] at hJ
  unfold zografBlockScale
  rw [hG, hM, hF, hJ]
  have hi : g-1-j-1=g-j-1-1 := by omega
  rw [hi]
  field_simp (disch := first | positivity | exact oddFactorial_real_ne_zero _ | exact factorial_real_ne_zero _ | nlinarith)
  ring

lemma zografBlockScale_index_succ (g j : ℕ) (hg : j+3 ≤ g) :
    zografBlockScale g (j+1) = zografBlockScale g j *
      ((6*(j:ℝ)+3)*(6*j+5)*(6*j+7))*((g:ℝ)-j-1) /
      (((j:ℝ)+1)*(6*g-6*j-7)*(6*g-6*j-9)*(6*g-6*j-11)) := by
  have hgr : (j:ℝ)+3 ≤ (g:ℝ) := by exact_mod_cast hg
  have hjr : 0 ≤ (j:ℝ) := Nat.cast_nonneg _
  have hJ : (oddFactorial (3*(j+1)):ℝ) =
      (oddFactorial (3*j):ℝ)*(6*(j:ℝ)+3)*(6*j+5)*(6*j+7) := by
    rw [show 3*(j+1)=3*j+3 by omega, oddFactorial_cast_add_three]
    push_cast
    ring
  have hM := oddFactorial_cast_sub_three (3*g-3*j-4) (by omega)
  rw [show 3*g-3*j-4-3=3*g-3*(j+1)-4 by omega] at hM
  have hmr : ((3*g-3*j-4:ℕ):ℝ)=3*(g:ℝ)-3*j-4 := by
    have : ((3*g-3*j-4:ℕ):ℝ)+3*(j:ℝ)+4=3*(g:ℝ) := by
      exact_mod_cast (show 3*g-3*j-4+3*j+4=3*g by omega)
    linarith
  rw [hmr] at hM
  have hF := factorial_cast_pred (g-j-1) (by omega)
  have hjr' : ((g-j-1:ℕ):ℝ)=(g:ℝ)-j-1 := by
    have : ((g-j-1:ℕ):ℝ)+(j:ℝ)+1=(g:ℝ) := by exact_mod_cast (show g-j-1+j+1=g by omega)
    linarith
  rw [hjr'] at hF
  have hfac : ((j+1).factorial:ℝ)=((j:ℝ)+1)*(j.factorial:ℝ) := by
    rw [Nat.factorial_succ]
    push_cast
    rfl
  unfold zografBlockScale
  rw [hJ, hM, hF, hfac]
  have hi : g-(j+1)-1=g-j-1-1 := by omega
  rw [hi]
  field_simp (disch := first | positivity | exact oddFactorial_real_ne_zero _ | exact factorial_real_ne_zero _ | nlinarith)
  ring

lemma zografBlockScale_genus_index_pred (g j : ℕ) (hg : j+2 ≤ g) (hj : 1 ≤ j) :
    zografBlockScale (g-1) (j-1) = zografBlockScale g j * (j:ℝ) *
      ((6*(g:ℝ)-1)*(6*g-3)*(6*g-5)) /
      (((g:ℝ)-1)*(6*j+1)*(6*j-1)*(6*j-3)) := by
  have hgr : (j:ℝ)+2 ≤ (g:ℝ) := by exact_mod_cast hg
  have hjr : (1:ℝ) ≤ (j:ℝ) := by exact_mod_cast hj
  have hG := oddFactorial_cast_sub_three (3*g-1) (by omega)
  rw [show 3*g-1-3=3*(g-1)-1 by omega] at hG
  simp only [Nat.cast_sub (by omega : 1 ≤ 3*g), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at hG
  have hJ := oddFactorial_cast_sub_three (3*j) (by omega)
  rw [show 3*j-3=3*(j-1) by omega] at hJ
  push_cast at hJ
  have hF := factorial_cast_pred (g-1) (by omega)
  rw [Nat.cast_sub (by omega : 1 ≤ g)] at hF
  norm_num only [Nat.cast_one] at hF
  have hfac := factorial_cast_pred j hj
  unfold zografBlockScale
  rw [hG, hJ, hF, hfac]
  have hi₁ : 3*(g-1)-3*(j-1)-4=3*g-3*j-4 := by omega
  have hi₂ : g-1-(j-1)-1=g-j-1 := by omega
  rw [hi₁, hi₂]
  field_simp (disch := first | positivity | exact oddFactorial_real_ne_zero _ | exact factorial_real_ne_zero _ | nlinarith)
  ring

/-- The one-point source in Zograf's difference recursion, in its original
factorial form. The two nonzero residues use the same binomial index. -/
def zografDifferenceSource (g k : ℕ) : ℝ :=
  if k%3=1 then
    (g.factorial:ℝ) / (((k/3+1).factorial:ℝ)*((g-(k/3+1)).factorial:ℝ)) *
      (oddFactorial (k+1):ℝ)*(oddFactorial (3*g-k-2):ℝ)/(oddFactorial (3*g-1):ℝ)
  else if k%3=2 then
    -(g.factorial:ℝ) / (((k/3+1).factorial:ℝ)*((g-(k/3+1)).factorial:ℝ)) *
      (oddFactorial k:ℝ)*(oddFactorial (3*g-k-1):ℝ)/(oddFactorial (3*g-1):ℝ)
  else 0

lemma zografDifferenceSource_three_mul (g j : ℕ) :
    zografDifferenceSource g (3*j) = 0 := by
  simp [zografDifferenceSource]

lemma zografDifferenceSource_neg_pair (g j : ℕ) :
    zografDifferenceSource g (3*j+2) = -zografDifferenceSource g (3*j+1) := by
  have hmod₁ : (3*j+1)%3=1 := by omega
  have hmod₂ : (3*j+2)%3=2 := by omega
  have hdiv₁ : (3*j+1)/3=j := by omega
  have hdiv₂ : (3*j+2)/3=j := by omega
  simp only [zografDifferenceSource, hmod₁, hmod₂, hdiv₁, hdiv₂,
    show ¬(2:ℕ)=1 by decide, ite_true, ite_false]
  rw [show 3*j+1+1=3*j+2 by omega, show 3*g-(3*j+2)-1=3*g-(3*j+1)-2 by omega]
  ring

lemma zografDifferenceSource_block (g j : ℕ) (hg : j+2 ≤ g) :
    zografDifferenceSource g (3*j+1) =
      (g:ℝ)*(6*j+3)*(6*j+5)*(6*g-6*j-5)/(j+1)*zografBlockScale g j := by
  have hmod : (3*j+1)%3=1 := by omega
  have hdiv : (3*j+1)/3=j := by omega
  have hidx : 3*g-(3*j+1)-2=(3*g-3*j-4)+1 := by omega
  have hmr : ((3*g-3*j-4:ℕ):ℝ)=3*(g:ℝ)-3*j-4 := by
    have : ((3*g-3*j-4:ℕ):ℝ)+3*(j:ℝ)+4=3*(g:ℝ) := by
      exact_mod_cast (show 3*g-3*j-4+3*j+4=3*g by omega)
    linarith
  unfold zografBlockScale
  simp only [zografDifferenceSource, hmod, hdiv, ite_true]
  rw [hidx, show 3*j+1+1=(3*j+1)+1 by rfl, oddFactorial_succ, oddFactorial_succ,
    oddFactorial_succ, factorial_cast_pred g (by omega), Nat.factorial_succ]
  push_cast
  rw [hmr, show g-(j+1)=g-j-1 by omega]
  field_simp (disch := first | positivity | exact oddFactorial_real_ne_zero _ | exact factorial_real_ne_zero _)
  ring

/-- The full RHS of Eq.(8), with explicit signed lower-row indices. -/
def zografDifferenceRecurrenceRHS (g k : ℕ) : ℝ :=
  (2*(g:ℝ)-3-2*k)*zografDifference g k +
    (4*(g:ℝ)/((6*g-1)*(6*g-3)*(6*g-5))) *
      ((2*(k:ℝ)+1)*(2*k-1)*(2*k-3)*zografDifferenceSigned (g-1) ((k:ℤ)-3) +
       3*(2*(k:ℝ)+1)*(2*k-1)*(6*g-3-2*k)*zografDifferenceSigned (g-1) ((k:ℤ)-2) +
       3*(2*(k:ℝ)+1)*(6*g-3-2*k)*(6*g-5-2*k)*zografDifferenceSigned (g-1) ((k:ℤ)-1) +
       (6*(g:ℝ)-3-2*k)*(6*g-5-2*k)*(6*g-7-2*k)*zografDifference (g-1) k) +
    zografDifferenceSource g k

set_option maxHeartbeats 3000000 in
lemma zografDifference_recurrence_mod_zero (g j : ℕ) (hj : 1 ≤ j) (hg : j+3 ≤ g) :
    (6*(g:ℝ)-3-2*(3*j))*zografDifference g (3*j+1) =
      zografDifferenceRecurrenceRHS g (3*j) := by
  have hgr : (j:ℝ)+3 ≤ (g:ℝ) := by exact_mod_cast hg
  have hjr : (1:ℝ) ≤ (j:ℝ) := by exact_mod_cast hj
  have hu := zografDifference_block_of_le g j (by omega)
  have hl := zografDifference_block_of_le (g-1) j (by omega)
  have hp := zografDifference_block_of_le (g-1) (j-1) (by omega)
  unfold zografDifferenceRecurrenceRHS
  rw [zografDifferenceSource_three_mul,
    show ((3*j:ℕ):ℤ)-3=((3*(j-1):ℕ):ℤ) by omega,
    show ((3*j:ℕ):ℤ)-2=((3*(j-1)+1:ℕ):ℤ) by omega,
    show ((3*j:ℕ):ℤ)-1=((3*(j-1)+2:ℕ):ℤ) by omega]
  simp only [zografDifferenceSigned_nat]
  rw [hu.1, hu.2.1, hp.1, hp.2.1, hp.2.2, hl.1,
    zografBlockScale_genus_index_pred g j (by omega) hj, zografBlockScale_genus_pred g j hg]
  simp only [Nat.cast_sub (by omega : 1 ≤ g), Nat.cast_sub hj, Nat.cast_mul, Nat.cast_ofNat,
    Nat.cast_one]
  field_simp (disch := first | positivity | linarith only [hgr, hjr])
  ring

set_option maxHeartbeats 3000000 in
lemma zografDifference_recurrence_mod_one (g j : ℕ) (hj : 1 ≤ j) (hg : j+3 ≤ g) :
    (6*(g:ℝ)-3-2*(3*j+1))*zografDifference g (3*j+2) =
      zografDifferenceRecurrenceRHS g (3*j+1) := by
  have hgr : (j:ℝ)+3 ≤ (g:ℝ) := by exact_mod_cast hg
  have hjr : (1:ℝ) ≤ (j:ℝ) := by exact_mod_cast hj
  have hu := zografDifference_block_of_le g j (by omega)
  have hl := zografDifference_block_of_le (g-1) j (by omega)
  have hp := zografDifference_block_of_le (g-1) (j-1) (by omega)
  unfold zografDifferenceRecurrenceRHS
  rw [zografDifferenceSource_block g j (by omega),
    show ((3*j+1:ℕ):ℤ)-3=((3*(j-1)+1:ℕ):ℤ) by omega,
    show ((3*j+1:ℕ):ℤ)-2=((3*(j-1)+2:ℕ):ℤ) by omega,
    show ((3*j+1:ℕ):ℤ)-1=((3*j:ℕ):ℤ) by omega]
  simp only [zografDifferenceSigned_nat]
  rw [hu.2.1, hu.2.2, hp.2.1, hp.2.2, hl.1, hl.2.1,
    zografBlockScale_genus_index_pred g j (by omega) hj, zografBlockScale_genus_pred g j hg]
  simp only [Nat.cast_sub (by omega : 1 ≤ g), Nat.cast_sub hj, Nat.cast_mul, Nat.cast_add,
    Nat.cast_ofNat, Nat.cast_one]
  field_simp (disch := first | positivity | linarith only [hgr, hjr])
  ring

set_option maxHeartbeats 3000000 in
lemma zografDifference_recurrence_mod_two (g j : ℕ) (hj : 1 ≤ j) (hg : j+3 ≤ g) :
    (6*(g:ℝ)-3-2*(3*j+2))*zografDifference g (3*j+3) =
      zografDifferenceRecurrenceRHS g (3*j+2) := by
  have hgr : (j:ℝ)+3 ≤ (g:ℝ) := by exact_mod_cast hg
  have hjr : (1:ℝ) ≤ (j:ℝ) := by exact_mod_cast hj
  have hu := zografDifference_block_of_le g j (by omega)
  have hl := zografDifference_block_of_le (g-1) j (by omega)
  have hp := zografDifference_block_of_le (g-1) (j-1) (by omega)
  have hn := zografDifference_block_of_le g (j+1) (by omega)
  unfold zografDifferenceRecurrenceRHS
  rw [zografDifferenceSource_neg_pair, zografDifferenceSource_block g j (by omega),
    show ((3*j+2:ℕ):ℤ)-3=((3*(j-1)+2:ℕ):ℤ) by omega,
    show ((3*j+2:ℕ):ℤ)-2=((3*j:ℕ):ℤ) by omega,
    show ((3*j+2:ℕ):ℤ)-1=((3*j+1:ℕ):ℤ) by omega,
    show 3*j+3=3*(j+1) by omega]
  simp only [zografDifferenceSigned_nat]
  rw [hu.2.2, hp.2.2, hl.1, hl.2.1, hl.2.2, hn.1,
    zografBlockScale_genus_index_pred g j (by omega) hj, zografBlockScale_genus_pred g j hg,
    zografBlockScale_index_succ g j hg]
  simp only [Nat.cast_sub (by omega : 1 ≤ g), Nat.cast_sub hj, Nat.cast_mul, Nat.cast_add,
    Nat.cast_ofNat, Nat.cast_one]
  field_simp (disch := first | positivity | linarith only [hgr, hjr])
  ring

lemma zografDifference_three (g : ℕ) (hg : 3 ≤ g) :
    zografDifference g 3 = -210*((g:ℝ)-1)/((6*g-1)*(6*g-3)*(6*g-5)*(6*g-7)) := by
  have hb := (zografDifference_block_of_le g 1 (by omega)).1
  have hT := zografBlockScale_index_succ g 0 (by omega)
  norm_num only [Nat.mul_one, Nat.cast_one, Nat.cast_zero, mul_one, mul_zero,
    Nat.zero_add, zero_add, sub_zero, add_zero, zero_mul] at hb hT
  rw [hb, hT, zografBlockScale_zero g (by omega)]
  have hgr : (3:ℝ) ≤ (g:ℝ) := by exact_mod_cast hg
  field_simp (disch := first | positivity | linarith only [hgr])
  ring

lemma zografDifferenceSource_one (g : ℕ) (hg : 2 ≤ g) :
    zografDifferenceSource g 1 = 15*(g:ℝ)/((6*g-1)*(6*g-3)) := by
  have hs := zografDifferenceSource_block g 0 (by omega)
  norm_num only [Nat.mul_zero, Nat.zero_add, Nat.cast_zero, mul_zero, zero_add,
    add_zero, sub_zero, div_one, mul_one] at hs
  rw [hs, zografBlockScale_zero g hg]
  have hgr : (2:ℝ) ≤ (g:ℝ) := by exact_mod_cast hg
  field_simp (disch := first | positivity | linarith only [hgr])
  ring

lemma zografDifference_recurrence_zero (g : ℕ) (hg : 2 ≤ g) :
    (6*(g:ℝ)-3)*zografDifference g 1 = zografDifferenceRecurrenceRHS g 0 := by
  unfold zografDifferenceRecurrenceRHS
  have hs : zografDifferenceSource g 0=0 := by simpa using zografDifferenceSource_three_mul g 0
  rw [hs]
  norm_num [zografDifferenceSigned]
  rw [zografDifference_one g (by omega), zografDifference_zero g (by omega),
    zografDifference_zero (g-1) (by omega), Nat.cast_sub (by omega : 1 ≤ g)]
  norm_num only [Nat.cast_one]
  have hgr : (2:ℝ) ≤ (g:ℝ) := by exact_mod_cast hg
  field_simp (disch := first | positivity | linarith only [hgr])
  ring

lemma zografDifference_recurrence_one (g : ℕ) (hg : 3 ≤ g) :
    (6*(g:ℝ)-5)*zografDifference g 2 = zografDifferenceRecurrenceRHS g 1 := by
  unfold zografDifferenceRecurrenceRHS
  rw [zografDifferenceSource_one g (by omega)]
  norm_num [zografDifferenceSigned]
  rw [zografDifference_two g (by omega), zografDifference_one g (by omega),
    zografDifference_zero (g-1) (by omega), zografDifference_one (g-1) (by omega),
    Nat.cast_sub (by omega : 1 ≤ g)]
  norm_num only [Nat.cast_one]
  have hgr : (3:ℝ) ≤ (g:ℝ) := by exact_mod_cast hg
  field_simp (disch := first | positivity | linarith only [hgr])
  ring

lemma zografDifference_recurrence_two (g : ℕ) (hg : 3 ≤ g) :
    (6*(g:ℝ)-7)*zografDifference g 3 = zografDifferenceRecurrenceRHS g 2 := by
  unfold zografDifferenceRecurrenceRHS
  have hs : zografDifferenceSource g 2 = -zografDifferenceSource g 1 := by
    simpa using zografDifferenceSource_neg_pair g 0
  rw [hs, zografDifferenceSource_one g (by omega)]
  norm_num [zografDifferenceSigned]
  rw [zografDifference_three g hg, zografDifference_two g (by omega),
    zografDifference_zero (g-1) (by omega), zografDifference_one (g-1) (by omega),
    zografDifference_two (g-1) (by omega), Nat.cast_sub (by omega : 1 ≤ g)]
  norm_num only [Nat.cast_one]
  have hgr : (3:ℝ) ≤ (g:ℝ) := by exact_mod_cast hg
  field_simp (disch := first | positivity | linarith only [hgr])
  ring

/-- Exact verification of Eq.(8) for the actual factorial candidate, on
precisely the half interval needed to determine all normalized differences. -/
theorem zografDifference_recurrence (g k : ℕ) (hg : 2 ≤ g) (hk : 2*(k+2) ≤ 3*g-1) :
    (6*(g:ℝ)-3-2*k)*zografDifference g (k+1) = zografDifferenceRecurrenceRHS g k := by
  by_cases hsmall : k < 3
  · interval_cases k
    · simpa using zografDifference_recurrence_zero g hg
    · simpa only [Nat.cast_one, Nat.reduceAdd,
        show 6*(g:ℝ)-3-2*1=6*g-5 by ring] using zografDifference_recurrence_one g (by omega)
    · simpa only [Nat.cast_ofNat, Nat.reduceAdd,
        show 6*(g:ℝ)-3-2*2=6*g-7 by ring] using zografDifference_recurrence_two g (by omega)
  · have hdecomp := Nat.mod_add_div k 3
    generalize hq : k/3=j at *
    have hj : 1 ≤ j := by omega
    have hgj : j+3 ≤ g := by omega
    have hr : k%3 < 3 := Nat.mod_lt _ (by decide)
    interval_cases r : k%3
    · have he : k=3*j := by omega
      clear hdecomp
      subst k
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using zografDifference_recurrence_mod_zero g j hj hgj
    · have he : k=3*j+1 := by omega
      clear hdecomp
      subst k
      simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one,
        show 3*j+1+1=3*j+2 by omega] using zografDifference_recurrence_mod_one g j hj hgj
    · have he : k=3*j+2 := by omega
      clear hdecomp
      subst k
      simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one,
        show 3*j+2+1=3*j+3 by omega] using zografDifference_recurrence_mod_two g j hj hgj

/-- The single center difference beyond the lower-genus half interval is
zero in even genus, matching the symmetry of the actual two-point correlator. -/
lemma zografDifference_even_center (j : ℕ) (hj : 1 ≤ j) :
    zografDifference (2*j) (3*j-1) = 0 := by
  have hmod : (3*j-1)%3=2 := by omega
  have hdiv : (3*j-1)/3=j-1 := by omega
  simp only [zografDifference, hmod, hdiv, show ¬(2:ℕ)=0 by decide,
    show ¬(2:ℕ)=1 by decide, ite_false]
  push_cast
  rw [Nat.cast_sub hj]
  norm_num only [Nat.cast_one]
  have hz : 2*(j:ℝ)-2*((j:ℝ)-1+1)=0 := by ring
  rw [hz]
  simp

end WP

