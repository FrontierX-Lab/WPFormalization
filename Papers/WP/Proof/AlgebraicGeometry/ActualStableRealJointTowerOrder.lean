import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointUniversalGluing

/-! Extracting the fifth-order coefficient on the parabolic specialization of the kernel. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Tower

open Universal Polynomial

local notation "t" => Polynomial.X

abbrev Poly := Polynomial ℝ

def axis : Polynomial Poly →+* Poly := evalRingHom (t + C (1 / 2 : ℝ) * t ^ 2)

theorem axis_C (p : Poly) : axis (C p) = p := by simp [axis]

theorem axis_zero : axis (kernel 0) = t + C (1 / 2 : ℝ) * t ^ 2 := by simp [axis,kernel]

theorem axis_one : axis (kernel 1) = -C (1 / 2 : ℝ) * t ^ 2 := by
  rw [kernel,map_sub,axis_C,show axis t = _ from axis_zero]
  ring

theorem axis_rec (i : ℕ) : axis (kernel (i+2)) =
    -t * axis (kernel i) - ((i+2 : ℕ) : Poly) * axis (kernel (i+1)) := by
  rw [kernel,map_sub,map_mul,map_mul,map_natCast,map_neg,axis_C]

theorem axis_large (i : ℕ) :
    ∃ q : Poly, axis (kernel (i+2)) = t ^ 3 * q ∧ q.eval 0 ≠ 0 := by
  induction i using Nat.twoStepInduction with
  | zero =>
    refine ⟨-C (1 / 2 : ℝ),?_,by norm_num⟩
    rw [axis_rec,axis_zero,axis_one]
    norm_num
    have h : 2 * C (1 / 2 : ℝ) = 1 := by rw [← map_ofNat C,← map_mul]; norm_num
    linear_combination t ^ 2 * h
  | one =>
    refine ⟨(2 : Poly),?_,by norm_num⟩
    rw [axis_rec,axis_one,axis_rec,axis_zero,axis_one]
    norm_num
    have h : 2 * C (1 / 2 : ℝ) = 1 := by rw [← map_ofNat C,← map_mul]; norm_num
    linear_combination (2 * t ^ 3 - 3 * t ^ 2) * h
  | more i ih jh =>
    obtain ⟨q,hq,_⟩ := ih
    obtain ⟨r,hr,hne⟩ := jh
    refine ⟨-t * q - ((i+4 : ℕ) : Poly) * r,?_,?_⟩
    · rw [axis_rec,hq,hr]
      ring
    simp only [eval_sub,eval_mul,eval_neg,eval_X,neg_zero,zero_mul,zero_sub,eval_natCast]
    exact neg_ne_zero.mpr (mul_ne_zero (by positivity) hne)

def grade {m : ℕ} (l : Fin m → ℕ) := ∑ i, min (i.val+1) 3 * l i

theorem axis_dvd (i : ℕ) : (t : Poly) ^ min (i+1) 3 ∣ axis (kernel i) := by
  rcases i with _|_|i
  · rw [axis_zero]
    exact ⟨1 + C (1 / 2 : ℝ) * t, by norm_num; ring⟩
  · rw [axis_one]
    exact ⟨-C (1 / 2 : ℝ), by norm_num⟩
  obtain ⟨q,hq,_⟩ := axis_large i
  rw [min_eq_right (by omega)]
  exact ⟨q,hq⟩

theorem axis_term_dvd (P : PsiTheory) (g : ℕ) {m : ℕ} (l : Fin m → ℕ)
    (h : 6 ≤ grade l) : (t : Poly) ^ 6 ∣ axis (term P g l) := by
  rw [term,map_mul,map_prod]
  apply dvd_mul_of_dvd_right
  apply dvd_trans (pow_dvd_pow (t : Poly) h)
  rw [grade,← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_dvd_prod_of_dvd
  intro i _
  rw [atomPoly,map_mul,map_pow,pow_mul]
  exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (axis_dvd i.val) _) _

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Tower
