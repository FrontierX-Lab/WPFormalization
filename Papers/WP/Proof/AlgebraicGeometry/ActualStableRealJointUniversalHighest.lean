import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointUniversalSymbols
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointUniversalDegrees

/-! Reading the three highest coefficients of the polynomial relation. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Universal

open Polynomial

theorem compare_three {m : ℕ} (hm : 6 ≤ m) (a b c d : ℝ)
    (h : ∀ k : ℕ, m - 2 ≤ k →
      (Polynomial.C (Polynomial.C a) * Polynomial.X ^ m +
        Polynomial.C (Polynomial.C b) * Polynomial.X ^ (m - 2) * kernel 1 +
        Polynomial.C (Polynomial.C c) * Polynomial.X ^ (m - 3) * kernel 2 +
        Polynomial.C (Polynomial.C d) * Polynomial.X ^ (m - 4) * kernel 1 ^ 2).coeff k = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  have hs (k : ℕ) (hk : m - 2 ≤ k) :
      (if k = m then Polynomial.C a else 0) +
        Polynomial.C b * (kernel 1).coeff (k - (m - 2)) +
        Polynomial.C c * (kernel 2).coeff (k - (m - 3)) +
        Polynomial.C d * (kernel 1 ^ 2).coeff (k - (m - 4)) = 0 := by
    have he := h k hk
    simp only [coeff_add, mul_assoc, coeff_C_mul_X_pow] at he
    simpa only [coeff_C_mul, coeff_X_pow_mul',
      ite_eq_left hk, ite_eq_left (show m - 3 ≤ k by omega),
      ite_eq_left (show m - 4 ≤ k by omega)] using he
  have h4 := hs m (by omega)
  have h3 := hs (m - 1) (by omega)
  have h2 := hs (m - 2) (by omega)
  rw [ite_eq_left rfl, show m - (m - 2) = 2 by omega, show m - (m - 3) = 3 by omega,
    show m - (m - 4) = 4 by omega] at h4
  rw [ite_eq_right (by omega : m - 1 ≠ m), show m - 1 - (m - 2) = 1 by omega,
    show m - 1 - (m - 3) = 2 by omega, show m - 1 - (m - 4) = 3 by omega] at h3
  rw [ite_eq_right (by omega : m - 2 ≠ m), Nat.sub_self, show m - 2 - (m - 3) = 1 by omega,
    show m - 2 - (m - 4) = 2 by omega] at h2
  have hsq : kernel 1 ^ 2 = Polynomial.C (Polynomial.X ^ 2) -
      Polynomial.C (2 * Polynomial.X) * Polynomial.X + Polynomial.X ^ 2 := by
    rw [kernel, map_pow, map_mul, map_ofNat]
    ring
  have hk2 : kernel 2 = Polynomial.C (2 - Polynomial.X) * Polynomial.X -
      Polynomial.C (2 * Polynomial.X) := by
    rw [kernel, kernel, kernel, map_sub, map_mul, map_ofNat]
    norm_num
    ring
  simp only [hsq, hk2] at h4 h3 h2
  simp only [kernel, coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow,
    coeff_X, coeff_C] at h4 h3 h2
  norm_num at h4 h3 h2
  rw [h3, map_zero, zero_mul, zero_add] at h2
  have h1 := congrArg (fun p : Polynomial ℝ => p.coeff 1) h2
  have h0 := congrArg (fun p : Polynomial ℝ => p.coeff 0) h2
  norm_num [coeff_add, coeff_sub, coeff_C_mul, coeff_X, coeff_C] at h1 h0
  exact ⟨h4, h3, by linarith, by linarith⟩

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Universal

end

/-! The top three coefficients involve just four partitions, independently of genus. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Universal

open PowerSeries

variable {m : ℕ} (P : PsiTheory) (g : ℕ)

def leadingWeight (a b c : ℕ) : ℝ :=
  signed P g (List.replicate a 2 ++ List.replicate b 3 ++ List.replicate c 4) *
    (1 / (a.factorial : ℝ)) * (1 / (b.factorial : ℝ)) * (1 / (c.factorial : ℝ))

theorem leading_term (hm : 6 ≤ m) (a b c : ℕ) :
    term P g (shape (m := m) a b c) =
      Polynomial.C (Polynomial.C (leadingWeight P g a b c)) *
        Polynomial.X ^ a * kernel 1 ^ b * kernel 2 ^ c := by
  rw [term,shape_degrees hm,shape_prod hm a b c atomPoly (by simp [atomPoly])]
  have h0 : kernel 0 = Polynomial.X := by rw [kernel]
  simp only [atomPoly,h0,leadingWeight,map_mul]
  ring

theorem leading_sum (hm : 6 ≤ m) (he : ∑ l ∈ backgrounds m, term P g l = 0)
    (k : ℕ) (hk : m - 2 ≤ k) :
    (Polynomial.C (Polynomial.C (leadingWeight P g m 0 0)) * Polynomial.X ^ m +
      Polynomial.C (Polynomial.C (leadingWeight P g (m-2) 1 0)) * Polynomial.X ^ (m-2) *
        kernel 1 +
      Polynomial.C (Polynomial.C (leadingWeight P g (m-3) 0 1)) * Polynomial.X ^ (m-3) *
        kernel 2 +
      Polynomial.C (Polynomial.C (leadingWeight P g (m-4) 2 0)) * Polynomial.X ^ (m-4) *
        kernel 1 ^ 2).coeff k = 0 := by
  let S : Finset (Fin m → ℕ) :=
    {shape m 0 0, shape (m-2) 1 0, shape (m-3) 0 1, shape (m-4) 2 0}
  have hs : S ⊆ backgrounds m := by
    intro l hl
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at hl
    rcases hl with rfl|rfl|rfl|rfl <;> exact shape_mem hm _ _ _ (by omega)
  have hc : (∑ l ∈ S, term P g l).coeff k = 0 := by
    rw [← Polynomial.coeff_zero k (R := Polynomial ℝ),← he,
      Polynomial.finsetSum_coeff,Polynomial.finsetSum_coeff]
    refine Finset.sum_subset hs ?_
    intro l hl hn
    apply Polynomial.coeff_eq_zero_of_natDegree_lt
    refine (term_bound P g l).trans_lt (lt_of_not_ge ?_)
    intro h
    apply hn
    simp only [S,Finset.mem_insert,Finset.mem_singleton]
    exact shape_cases hm hl (hk.trans h)
  simpa [S,Finset.sum_insert,shape_inj hm,leading_term P g hm,add_assoc] using hc

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Universal

end

/-! Top three coefficients determine four families of actual pure intersections. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Universal

open Descendant

variable (P : PsiTheory) (g : ℕ)

private theorem read_weight (a b c : ℕ) (h : leadingWeight P g a b c = 0) :
    let d : List ℤ := List.replicate a 2 ++ List.replicate b 3 ++ List.replicate c 4
    geometricPsi g d = P.psi g d := by
  have hn (k : ℕ) : (1 / (k.factorial : ℝ)) ≠ 0 := by positivity
  unfold leadingWeight at h
  have hz := (mul_eq_zero.mp ((mul_eq_zero.mp
    ((mul_eq_zero.mp h).resolve_right (hn c))).resolve_right (hn b))).resolve_right (hn a)
  simpa [signed,defect,sub_eq_zero] using hz

theorem top_four (hg : 3 ≤ g) :
    let m := 3*g-3
    let t := fun n => List.replicate n (2 : ℤ)
    geometricPsi g (t m) = P.psi g (t m) ∧
    geometricPsi g (3 :: t (m-2)) = P.psi g (3 :: t (m-2)) ∧
    geometricPsi g (4 :: t (m-3)) = P.psi g (4 :: t (m-3)) ∧
    geometricPsi g (3 :: 3 :: t (m-4)) = P.psi g (3 :: 3 :: t (m-4)) := by
  have hm : 6 ≤ 3*g-3 := by omega
  obtain ⟨a,b,c,d⟩ := compare_three hm _ _ _ _
    (leading_sum P g hm (cancel_backgrounds P g hg))
  have move (x : List ℤ) (k : ℕ) :
      (x ++ List.replicate k 2).Perm (List.replicate k 2 ++ x) := List.perm_append_comm
  refine ⟨?_,use_permutation P (move [3] _) ?_,use_permutation P (move [4] _) ?_,
    use_permutation P (move [3,3] _) ?_⟩
  · simpa using read_weight P g _ _ _ a
  · simpa using read_weight P g _ _ _ b
  · simpa using read_weight P g _ _ _ c
  · simpa using read_weight P g _ _ _ d

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Universal

end
