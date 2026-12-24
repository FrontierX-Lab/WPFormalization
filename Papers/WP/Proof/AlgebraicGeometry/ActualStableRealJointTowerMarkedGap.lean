import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointTowerMarkedSum
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointTowerRecurrence

/-! Extract the two-point defect directly from the first marked characteristic. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Tower

open Universal Polynomial

local notation "t" => Polynomial.X

variable {m : ℕ} (P : PsiTheory) (g : ℕ)

private theorem marked_tip_dvd (hm : 6 ≤ m) (u : Fin m) (hu : u.val = m - 3)
    (hs : ∑ l ∈ backgrounds m, markedTerm P g l = 0) :
    (t : Poly) ^ 6 ∣ axis (term P g (tip u 2 0)) := by
  have ha : tip u 2 0 ∈ backgrounds m := by
    rw [mem_backgrounds_iff,tip_weight hm]
    omega
  have he := congrArg axis hs
  rw [map_sum,map_zero,← Finset.add_sum_erase _ _ ha,add_eq_zero_iff_eq_neg] at he
  have hw : markedTerm P g (tip u 2 0) = term P g (tip u 2 0) := by
    rw [markedTerm,← (tip_perm hm u 2 0).length_eq]
    norm_num
  rw [← hw,he]
  apply dvd_neg.mpr
  apply Finset.dvd_sum
  intro l hl
  obtain ⟨hk,hl'⟩ := Finset.mem_erase.mp hl
  by_cases hn : l = tip u 0 1
  · rw [hn,markedTerm,← (tip_perm hm u 0 1).length_eq]
    norm_num
  by_cases h : 6 ≤ grade l
  · rw [markedTerm,map_mul]
    exact dvd_mul_of_dvd_right (axis_term_dvd P g l h) _
  rw [markedTerm,short_term P g hm u hu hl' hk hn (by omega),mul_zero,map_zero]
  exact dvd_zero _

private theorem marked_extract (a : ℝ) (q : Poly) (hq : q.eval 0 ≠ 0)
    (h : (t : Poly) ^ 6 ∣
      C a * (C (1 / 2 : ℝ) * (t + C (1 / 2 : ℝ) * t ^ 2) ^ 2 * (t ^ 3 * q))) : a = 0 := by
  obtain ⟨r,hr⟩ := h
  have he : C a * (1 + C (1 / 2 : ℝ) * t) ^ 2 * C (1 / 2 : ℝ) * q = t * r := by
    apply mul_left_cancel₀ (show (t : Poly) ^ 5 ≠ 0 by exact pow_ne_zero _ X_ne_zero)
    linear_combination hr
  have hz := congrArg (eval 0) he
  simp only [eval_mul,eval_add,eval_C,eval_pow,eval_one,eval_X,
    mul_zero,zero_mul,add_zero,one_pow,mul_one] at hz
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right hq)).resolve_right (by norm_num)

private theorem marked_pair (hm : 6 ≤ m) (hs : ∑ l ∈ backgrounds m, markedTerm P g l = 0) :
    signed P g [m - 1,2,2] = 0 := by
  let u : Fin m := ⟨m-3,by omega⟩
  have hu : u.val = m - 3 := rfl
  have hi : 3 ≤ u.val := by omega
  obtain ⟨q,hq,hne⟩ := axis_large (u.val-2)
  rw [Nat.sub_add_cancel (by omega : 2 ≤ u.val)] at hq
  have h := marked_tip_dvd P g hm u hu hs
  rw [tip_term P g hm u hi,show u.val + 2 = m - 1 by omega] at h
  simp only [List.replicate_succ,List.replicate_zero,List.nil_append,List.cons_append,
    atomPoly,map_mul,map_pow,axis_C,axis_zero,hq] at h
  norm_num [Nat.factorial] at h
  exact marked_extract _ q hne h

theorem marked_defect (hg : 4 ≤ g)
    (hx : ∀ n : ℕ, mixedGap P g (1 :: List.replicate n 0) ((3*g-3)+n) = 0) :
    defect P g [3 * (g : ℤ) - 4,3] = 0 := by
  rw [primitive P g hg]
  have h := marked_pair P g (m := 3*g-3) (by omega) (marked_cancel P g (by omega) hx)
  have hc : Int.ofNat (3*g-3-1) = 3 * (g : ℤ) - 4 := by
    change ((3*g-3-1 : ℕ) : ℤ) = _
    omega
  simp only [signed,List.map_cons,List.map_nil,hc] at h
  exact h

open WP.Analysis.DifferentialPolynomials

theorem gap_of_marked (hg : 4 ≤ g)
    (hx : ∀ n : ℕ, mixedGap topologicalPsiTheory g (1 :: List.replicate n 0) ((3*g-3)+n) = 0) :
    gap g = 0 := marked_defect _ g hg hx

theorem tests_of_marked (hg : 5 ≤ g)
    (hx : ∀ k : ℕ, 4 ≤ k → ∀ n : ℕ,
      mixedGap topologicalPsiTheory k (1 :: List.replicate n 0) ((3*k-3)+n) = 0) :
    test g [3] ∧ test g [2,2] := by
  have h := gap_of_marked g (by omega) (hx g (by omega))
  have p := gap_of_marked (g-1) (by omega) (hx (g-1) (by omega))
  rw [(recurrence g hg).1,(recurrence g hg).2,h,p,mul_zero,mul_zero,zero_div]
  exact ⟨rfl,rfl⟩

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Tower
