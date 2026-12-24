import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointTowerTip

/-! A universal identity relating two- and three-point geometric defects. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Tower

open Universal Polynomial

local notation "t" => Polynomial.X

variable {m : ℕ} (P : PsiTheory) (g : ℕ)

private theorem pair_axis (hm : 6 ≤ m) (u : Fin m) (hu : u.val = m - 3)
    (hs : ∑ l ∈ backgrounds m, term P g l = 0) :
    (t : Poly) ^ 6 ∣ axis (term P g (tip u 2 0)) + axis (term P g (tip u 0 1)) := by
  have ha : tip u 2 0 ∈ backgrounds m := by
    rw [mem_backgrounds_iff,tip_weight hm]
    omega
  have hb : tip u 0 1 ∈ (backgrounds m).erase (tip u 2 0) := by
    rw [Finset.mem_erase,mem_backgrounds_iff,tip_weight hm]
    refine ⟨?_,by omega⟩
    intro he
    let i : Fin m := ⟨0,by omega⟩
    have hi : i ≠ u := fun h => by have heq := congrArg Fin.val h; simp [i] at heq; omega
    have hx := congrFun he i
    rw [tip,tip,Function.update_of_ne hi,Function.update_of_ne hi] at hx
    change 0 = 2 at hx
    omega
  have he := congrArg axis hs
  rw [map_sum,map_zero,← Finset.add_sum_erase _ _ ha,
    ← Finset.add_sum_erase _ _ hb,← add_assoc,add_eq_zero_iff_eq_neg] at he
  rw [he]
  apply dvd_neg.mpr
  apply Finset.dvd_sum
  intro l hl
  obtain ⟨hn,hz⟩ := Finset.mem_erase.mp hl
  obtain ⟨hk,hl'⟩ := Finset.mem_erase.mp hz
  by_cases h : 6 ≤ grade l
  · exact axis_term_dvd P g l h
  rw [short_term P g hm u hu hl' hk hn (by omega),map_zero]
  exact dvd_zero _

private theorem extract (a b : ℝ) (q : Poly) (hq : q.eval 0 ≠ 0)
    (h : (t : Poly) ^ 6 ∣
      C a * (C (1 / 2 : ℝ) * (t + C (1 / 2 : ℝ) * t ^ 2) ^ 2 * (t ^ 3 * q)) +
      -(C b * (C (1 / 2 : ℝ) * t ^ 2 * (t ^ 3 * q)))) : a = b := by
  obtain ⟨r,hr⟩ := h
  have he : (C a * (1 + C (1 / 2 : ℝ) * t) ^ 2 - C b) * C (1 / 2 : ℝ) * q = t * r := by
    apply mul_left_cancel₀ (show (t : Poly) ^ 5 ≠ 0 by exact pow_ne_zero _ X_ne_zero)
    linear_combination hr
  have hz := congrArg (eval 0) he
  simp only [eval_mul,eval_sub,eval_add,eval_C,eval_pow,eval_one,eval_X,
    mul_zero,zero_mul,add_zero,one_pow,mul_one] at hz
  exact sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right hq)).resolve_right
    (by norm_num))

private theorem signed_pair (hm : 6 ≤ m) (hs : ∑ l ∈ backgrounds m, term P g l = 0) :
    signed P g [m - 1,3] = signed P g [m - 1,2,2] := by
  let u : Fin m := ⟨m-3,by omega⟩
  have hu : u.val = m - 3 := rfl
  have hi : 3 ≤ u.val := by omega
  obtain ⟨q,hq,hne⟩ := axis_large (u.val-2)
  rw [Nat.sub_add_cancel (by omega : 2 ≤ u.val)] at hq
  have h := pair_axis P g hm u hu hs
  rw [tip_term P g hm u hi,tip_term P g hm u hi,
    show u.val + 2 = m - 1 by omega] at h
  simp only [List.replicate_succ,List.replicate_zero,List.nil_append,List.cons_append,
    atomPoly,map_mul,map_pow,axis_C,axis_zero,axis_one,hq] at h
  norm_num [Nat.factorial] at h
  exact (extract _ _ q hne h).symm

theorem primitive (hg : 4 ≤ g) :
    defect P g [3 * (g : ℤ) - 4,3] = defect P g [3 * (g : ℤ) - 4,2,2] := by
  have h := signed_pair P g (m := 3*g-3) (by omega) (cancel_backgrounds P g (by omega))
  have hc : Int.ofNat (3*g-3-1) = 3 * (g : ℤ) - 4 := by
    change ((3*g-3-1 : ℕ) : ℤ) = _
    omega
  simp only [signed,List.map_cons,List.map_nil,hc] at h
  exact h

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Tower
