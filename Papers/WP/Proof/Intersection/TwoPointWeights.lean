import Papers.WP.Proof.Intersection.TwoPointNormalization

noncomputable section
namespace WP

def twoPointNatWeight (g k : ℕ) : ℝ :=
  (oddFactorial k : ℝ)*(oddFactorial (3*g-1-k):ℝ)/(oddFactorial (3*g-1):ℝ)

def twoPointGenusDenominator (g : ℕ) : ℝ := (6*(g:ℝ)-1)*(6*g-3)*(6*g-5)

def twoPointLowerFactor (g k r : ℕ) : ℝ :=
  if r=0 then (6*(g:ℝ)-1-2*k)*(6*g-3-2*k)*(6*g-5-2*k)
  else if r=1 then (2*(k:ℝ)+1)*(6*g-1-2*k)*(6*g-3-2*k)
  else if r=2 then (2*(k:ℝ)+1)*(2*k-1)*(6*g-1-2*k)
  else (2*(k:ℝ)+1)*(2*k-1)*(2*k-3)

lemma normalizedTwoPoint_nat (P : PsiTheory) (g k : ℕ) (_hg : 1 ≤ g) :
    normalizedTwoPoint P g k = twoPointNatWeight g k * twoPointCoefficient P g k := by
  unfold normalizedTwoPoint twoPointNatWeight
  rw [Int.toNat_natCast, show (3*(g:ℤ)-1-k).toNat=3*g-1-k by omega]

lemma oddFactorial_real_add_three (n : ℕ) :
    (oddFactorial (n+3):ℝ) =
      (oddFactorial n:ℝ)*(2*n+3)*(2*n+5)*(2*n+7) := by
  rw [show n+3=n+1+1+1 by omega, oddFactorial_succ, oddFactorial_succ, oddFactorial_succ]
  push_cast
  ring

lemma twoPointNatWeight_lower (g k r : ℕ) (hg : 2 ≤ g) (hk : k ≤ 3*g-4)
    (hr : r ≤ 3) (hrk : r ≤ k) :
    twoPointGenusDenominator g * twoPointNatWeight g k =
      twoPointLowerFactor g k r * twoPointNatWeight (g-1) (k-r) := by
  let m := k-r
  let n := 3*g-4-k+r
  have hm : k=m+r := by dsimp [m]; omega
  have hn : 3*g-1-k=n+(3-r) := by dsimp [n]; omega
  have hd : 3*g-1=m+n+3 := by dsimp [m,n]; omega
  have he : 3*(g-1)-1=m+n := by dsimp [m,n]; omega
  have hf : 3*(g-1)-1-(k-r)=n := by dsimp [m,n]; omega
  have hmreal : (m:ℝ)=(k:ℝ)-r := by exact_mod_cast (show (m:ℤ)=(k:ℤ)-r by dsimp [m]; omega)
  have hnreal : (n:ℝ)=3*(g:ℝ)-4-k+r := by
    exact_mod_cast (show (n:ℤ)=3*(g:ℤ)-4-k+r by dsimp [n]; omega)
  unfold twoPointNatWeight twoPointGenusDenominator
  rw [hf, he, hn, hd]
  change _ = _ * ((oddFactorial m:ℝ)*(oddFactorial n:ℝ)/(oddFactorial (m+n):ℝ))
  rw [hm, oddFactorial_real_add_three]
  have hF : (oddFactorial (m+n):ℝ) ≠ 0 := by exact_mod_cast oddFactorial_ne_zero (m+n)
  interval_cases r <;> norm_num only [twoPointLowerFactor, Nat.reduceSub, Nat.add_zero,
    Nat.reduceEqDiff, ite_true, ite_false] <;>
    simp only [show ∀a:ℕ, a+2=a+1+1 by omega, oddFactorial_succ,
      Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat] <;>
    field_simp [hF] <;> rw [hmreal, hnreal] <;>
    norm_num only [Nat.cast_ofNat] <;> ring

lemma twoPointNatWeight_lower_coefficient (P : PsiTheory) (g k r : ℕ)
    (hg : 2 ≤ g) (hk : k ≤ 3*g-4) (hr : r ≤ 3) :
    twoPointGenusDenominator g * twoPointNatWeight g k *
      twoPointCoefficient P (g-1) ((k:ℤ)-r) =
    twoPointLowerFactor g k r * normalizedTwoPoint P (g-1) ((k:ℤ)-r) := by
  by_cases hrk : r ≤ k
  · rw [show (k:ℤ)-r=((k-r:ℕ):ℤ) by omega, normalizedTwoPoint_nat P (g-1) (k-r) (by omega),
      twoPointNatWeight_lower g k r hg hk hr hrk]
    ring
  · rw [twoPointCoefficient_of_neg P (g-1) _ (by omega),
      normalizedTwoPoint_of_neg P (g-1) _ (by omega)]
    ring

lemma twoPointNatWeight_succ (g k : ℕ) (hg : 1 ≤ g) (hk : k+1 ≤ 3*g-1) :
    (2*(k:ℝ)+3)*twoPointNatWeight g k =
      (6*(g:ℝ)-1-2*k)*twoPointNatWeight g (k+1) := by
  have hn : 3*g-1-k=(3*g-1-(k+1))+1 := by omega
  have hc : ((3*g-1-(k+1):ℕ):ℝ)=3*(g:ℝ)-2-k := by
    exact_mod_cast (show ((3*g-1-(k+1):ℕ):ℤ)=3*(g:ℤ)-2-k by omega)
  unfold twoPointNatWeight
  rw [hn, oddFactorial_succ, oddFactorial_succ]
  push_cast
  rw [hc]
  ring

end WP
