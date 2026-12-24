import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointUniversalSymbols

/-! The string equation and the marked characteristic with one insertion of degree one. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Universal

open Bessel (b b_deriv picked dropOne picked_eq)
open PowerSeries

variable (P : PsiTheory) (g : ℕ)

theorem cusp_vanish (hg : 3 ≤ g) (n : ℕ) : cusp P g n = 0 := by
  induction n with
  | zero =>
    have h := eval_sum P g (3*g-3)
    rw [cancel_backgrounds P g hg,map_zero,eq_comm] at h
    simpa [cusp,series] using
      (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ PowerSeries.X_ne_zero)
  | succ n ih =>
    rw [cusp_next P g hg,ih,map_zero,mul_zero,add_zero]

private theorem marked_puncture (hg : 3 ≤ g) (n : ℕ) {N : ℕ} (l : Fin N → ℕ) :
    signed P g ((1 :: List.replicate (n+1) 0) ++ backgroundDegrees l) =
      signed P g (List.replicate (n+1) 0 ++ backgroundDegrees l) +
      ∑ i : Fin N, (l i : ℝ) * signed P g
        (((i.val+1) :: 1 :: List.replicate n 0) ++ backgroundDegrees (dropOne l i)) := by
  let d := 1 :: List.replicate n (0 : ℤ)
  have hs : Stable g d.length := by unfold Stable; omega
  have hm := defect_marked P g d hs l
  have hz : (∑ j ∈ Finset.range d.length,
      defect P g (d.set j (d[j]!-1) ++ (backgroundDegrees l).map Int.ofNat)) =
      defect P g ((0 :: List.replicate n 0) ++ (backgroundDegrees l).map Int.ofNat) := by
    rw [Finset.sum_eq_single 0]
    · simp [d]
    · intro j hj hne
      have hj' := Finset.mem_range.mp hj
      have he : d[j]! = 0 := by
        rw [getElem!_pos d j hj']
        cases j with
        | zero => contradiction
        | succ k => simp [d]
      apply defect_vanish P
      exact Or.inr (Or.inl ⟨_, List.mem_append_left _
        (List.mem_set hj' _), by norm_num [he]⟩)
    · simp [d]
  rw [hz] at hm
  simp only [signed,List.replicate_succ,List.cons_append,List.map_cons,List.map_append,
    List.map_replicate,dropOne]
  refine Eq.trans (defect_perm P g _ _ (List.Perm.swap _ _ _)) hm

private theorem marked_string (hg : 3 ≤ g) (n N : ℕ) :
    series P g (1 :: List.replicate (n+1) 0) N =
      series P g (List.replicate (n+1) 0) N +
      ∑ i : Fin N, b i.val *
        series P g ((i.val + 1) :: 1 :: List.replicate n 0) (N-(i.val+1)) := by
  simp_rw [← pick_series,Finset.mul_sum]
  rw [Finset.sum_comm,series,series,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro l _
  rw [marked_puncture P g hg,map_add,add_mul,map_sum,Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul,map_natCast,mul_right_comm,picked_eq]
  ring

def markedCusp (n : ℕ) := series P g (1 :: List.replicate n 0) ((3*g-3)+n)

theorem markedCusp_next (hg : 3 ≤ g) (n : ℕ) : markedCusp P g (n+1) =
    derivative (markedCusp P g n) +
      (↑(2*g-2 : ℕ) + ((n+1 : ℕ) : PowerSeries ℝ)) * b 0 * markedCusp P g n := by
  rw [markedCusp,marked_string P g hg,← cusp,cusp_vanish P g hg,zero_add,
    show (3*g-3) + (n+1) = (3*g-3) + n + 1 by omega,Fin.sum_univ_succ]
  simp only [Fin.val_zero,zero_add,Nat.add_sub_cancel,Fin.val_succ,Nat.add_sub_add_right]
  rw [series_dilaton P g hg,List.length_cons,List.length_replicate,markedCusp,series_deriv]
  simp_rw [b_deriv,add_mul (b _),Finset.sum_add_distrib]
  rw [mul_add,Finset.mul_sum]
  simp only [mul_assoc]
  ring

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Universal
