import Papers.WP.Proof.Intersection.TwoPointCoefficientRecurrence
import Papers.WP.Proof.Intersection.PrimitiveNormalized

noncomputable section
namespace WP

/-- The dimensionless Zograf normalization of the actual two-correlator. -/
def normalizedTwoPoint (P : PsiTheory) (g : ℕ) (k : ℤ) : ℝ :=
  (oddFactorial k.toNat : ℝ) * (oddFactorial (3*(g:ℤ)-1-k).toNat : ℝ) /
    (oddFactorial (3*g-1) : ℝ) * twoPointCoefficient P g k

lemma normalizedTwoPoint_of_neg (P : PsiTheory) (g : ℕ) (k : ℤ) (hk : k < 0) :
    normalizedTwoPoint P g k = 0 := by
  simp only [normalizedTwoPoint, twoPointCoefficient_of_neg P g k hk, mul_zero]

lemma normalizedTwoPoint_of_gt (P : PsiTheory) (g : ℕ) (k : ℤ)
    (hk : 3*(g:ℤ)-1 < k) : normalizedTwoPoint P g k = 0 := by
  simp only [normalizedTwoPoint, twoPointCoefficient_of_gt P g k hk, mul_zero]

lemma normalizedTwoPoint_symm (P : PsiTheory) (g : ℕ) (k : ℤ) :
    normalizedTwoPoint P g k = normalizedTwoPoint P g (3*(g:ℤ)-1-k) := by
  unfold normalizedTwoPoint twoPointCoefficient
  rw [show 3*(g:ℤ)-1-(3*(g:ℤ)-1-k)=k by ring,
    P.symmetry g [k,3*(g:ℤ)-1-k] [3*(g:ℤ)-1-k,k] (List.Perm.swap ..)]
  ring

lemma twoPointCoefficient_zero (P : PsiTheory) (g : ℕ) (hg : 1 ≤ g) :
    twoPointCoefficient P g 0 = 1 := by
  have hs := psi_zeros_single P g 1 hg (3*(g:ℤ)-1)
  have ho := one_point_from_kdv P g hg
  have hi : 3*(g:ℤ)-1-1 = ((3*g-2:ℕ):ℤ) := by omega
  simp only [List.replicate_one, List.cons_append, List.nil_append, Nat.cast_one, hi] at hs
  simp only [pure, List.map_cons, List.map_nil, Int.ofNat_eq_natCast] at ho
  unfold twoPointCoefficient
  rw [sub_zero, hs, ho]
  unfold twoPointScale
  field_simp

lemma normalizedTwoPoint_zero (P : PsiTheory) (g : ℕ) (hg : 1 ≤ g) :
    normalizedTwoPoint P g 0 = 1 := by
  rw [normalizedTwoPoint, twoPointCoefficient_zero P g hg]
  have hi : (3*(g:ℤ)-1-0).toNat = 3*g-1 := by omega
  rw [hi]
  simp only [Int.toNat_zero, show oddFactorial 0=1 by decide, Nat.cast_one, one_mul, mul_one]
  exact div_self (by exact_mod_cast oddFactorial_ne_zero (3*g-1))

lemma twoPointCoefficient_one (P : PsiTheory) (g : ℕ) (hg : 1 ≤ g) :
    twoPointCoefficient P g 1 = 2*(g:ℝ)-1 := by
  have hd := P.dilaton g [3*(g:ℤ)-2] (by simp [Stable]; omega)
  have ho := one_point_from_kdv P g hg
  have hi : 3*(g:ℤ)-2 = ((3*g-2:ℕ):ℤ) := by omega
  simp only [pure, List.map_cons, List.map_nil, Int.ofNat_eq_natCast] at ho
  simp only [List.length_cons, List.length_nil, Nat.cast_one, zero_add] at hd
  unfold twoPointCoefficient
  rw [show 3*(g:ℤ)-1-1=3*(g:ℤ)-2 by ring, hd, hi, ho]
  unfold twoPointScale
  field_simp
  ring

lemma normalizedTwoPoint_one (P : PsiTheory) (g : ℕ) (hg : 1 ≤ g) :
    normalizedTwoPoint P g 1 = (6*(g:ℝ)-3)/(6*g-1) := by
  rw [normalizedTwoPoint, twoPointCoefficient_one P g hg]
  have hi : (3*(g:ℤ)-1-1).toNat = 3*g-2 := by omega
  rw [hi, show 3*g-1=(3*g-2)+1 by omega, oddFactorial_succ]
  have hc : ((3*g-2:ℕ):ℝ)=3*(g:ℝ)-2 := by
    exact_mod_cast (show ((3*g-2:ℕ):ℤ)=3*(g:ℤ)-2 by omega)
  norm_num only [Int.toNat_one, show oddFactorial 1=3 by decide, Nat.cast_mul, Nat.cast_add,
    Nat.cast_ofNat]
  rw [hc]
  have hfac : (oddFactorial (3*g-2):ℝ) ≠ 0 := by exact_mod_cast oddFactorial_ne_zero (3*g-2)
  have hgr : (1:ℝ) ≤ g := by exact_mod_cast hg
  have hden : 6*(g:ℝ)-1 ≠ 0 := by linarith
  field_simp [hfac, hden]
  ring

/-- The adjacent normalized difference, including the natural boundary jump. -/
def normalizedTwoPointDifference (P : PsiTheory) (g : ℕ) (k : ℤ) : ℝ :=
  normalizedTwoPoint P g (k+1) - normalizedTwoPoint P g k

lemma normalizedTwoPointDifference_neg_one (P : PsiTheory) (g : ℕ) (hg : 1 ≤ g) :
    normalizedTwoPointDifference P g (-1) = 1 := by
  simp [normalizedTwoPointDifference, normalizedTwoPoint_zero P g hg,
    normalizedTwoPoint_of_neg P g (-1) (by omega)]

lemma normalizedTwoPointDifference_of_lt (P : PsiTheory) (g : ℕ) (k : ℤ) (hk : k < -1) :
    normalizedTwoPointDifference P g k = 0 := by
  rw [normalizedTwoPointDifference, normalizedTwoPoint_of_neg P g _ (by omega),
    normalizedTwoPoint_of_neg P g _ (by omega), sub_self]

lemma normalizedTwoPointDifference_zero (P : PsiTheory) (g : ℕ) (hg : 1 ≤ g) :
    normalizedTwoPointDifference P g 0 = -2/(6*(g:ℝ)-1) := by
  rw [normalizedTwoPointDifference, zero_add, normalizedTwoPoint_one P g hg,
    normalizedTwoPoint_zero P g hg]
  have hgr : (1:ℝ) ≤ g := by exact_mod_cast hg
  have hden : 6*(g:ℝ)-1 ≠ 0 := by linarith
  field_simp [hden]
  ring

lemma normalizedTwoPointDifference_center (P : PsiTheory) (g k : ℕ) (hk : 2*k=3*g-2)
    (hg : 1 ≤ g) : normalizedTwoPointDifference P g k = 0 := by
  unfold normalizedTwoPointDifference
  have hi : (k:ℤ)+1 = 3*(g:ℤ)-1-k := by omega
  rw [hi, ← normalizedTwoPoint_symm, sub_self]

end WP
