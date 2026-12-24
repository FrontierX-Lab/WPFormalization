import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointTowerMarkedSum

/-! A fixed positive marking over an arbitrary number of cusp marks. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Universal

open Bessel (b b_deriv picked dropOne picked_eq)
open PowerSeries

variable (P : PsiTheory) (g : ℕ)

private theorem higher_puncture (hg : 3 ≤ g) (r : ℕ) (n : ℕ) {N : ℕ} (l : Fin N → ℕ) :
    signed P g (((r+1) :: List.replicate (n+1) 0) ++ backgroundDegrees l) =
      signed P g ((r :: List.replicate n 0) ++ backgroundDegrees l) +
      ∑ i : Fin N, (l i : ℝ) * signed P g
        (((i.val+1) :: (r+1) :: List.replicate n 0) ++ backgroundDegrees (dropOne l i)) := by
  let d := ((r+1 : ℕ) : ℤ) :: List.replicate n (0 : ℤ)
  have hs : Stable g d.length := by unfold Stable; omega
  have hm := defect_marked P g d hs l
  have hz : (∑ j ∈ Finset.range d.length,
      defect P g (d.set j (d[j]!-1) ++ (backgroundDegrees l).map Int.ofNat)) =
      defect P g (((r : ℤ) :: List.replicate n 0) ++ (backgroundDegrees l).map Int.ofNat) := by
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

private theorem higher_string (hg : 3 ≤ g) (r : ℕ) (n N : ℕ) :
    series P g ((r+1) :: List.replicate (n+1) 0) N =
      series P g (r :: List.replicate n 0) N +
      ∑ i : Fin N, b i.val *
        series P g ((i.val + 1) :: (r+1) :: List.replicate n 0) (N-(i.val+1)) := by
  simp_rw [← pick_series,Finset.mul_sum]
  rw [Finset.sum_comm,series,series,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro l _
  rw [higher_puncture P g hg r,map_add,add_mul,map_sum,Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul,map_natCast,mul_right_comm,picked_eq]
  ring

def higherCusp (r m n : ℕ) := series P g ((r+1) :: List.replicate n 0) (m+n)

theorem higherCusp_next (hg : 3 ≤ g) (r m : ℕ)
    (hp : ∀ n : ℕ, series P g (r :: List.replicate n 0) (m+(n+1)) = 0) (n : ℕ) :
    higherCusp P g r m (n+1) = derivative (higherCusp P g r m n) +
      (↑(2*g-2 : ℕ) + ((n+1 : ℕ) : PowerSeries ℝ)) * b 0 * higherCusp P g r m n := by
  rw [higherCusp,higher_string P g hg,hp,zero_add,
    show m + (n+1) = m + n + 1 by omega,Fin.sum_univ_succ]
  simp only [Fin.val_zero,zero_add,Nat.add_sub_cancel,Fin.val_succ,Nat.add_sub_add_right]
  rw [series_dilaton P g hg,List.length_cons,List.length_replicate,higherCusp,series_deriv]
  simp_rw [b_deriv,add_mul (b _),Finset.sum_add_distrib]
  rw [mul_add,Finset.mul_sum]
  simp only [mul_assoc]
  ring

theorem higherCusp_vanish (hg : 3 ≤ g) (r m : ℕ)
    (hp : ∀ n : ℕ, series P g (r :: List.replicate n 0) (m+(n+1)) = 0)
    (hx : ∀ n : ℕ, mixedGap P g ((r+1) :: List.replicate n 0) (m+n) = 0)
    (n : ℕ) : higherCusp P g r m n = 0 := by
  apply PowerSeries.ext
  intro k
  rw [map_zero]
  induction k using Nat.strong_induction_on generalizing n with
  | h k ih =>
    cases k with
    | zero => rw [coeff_zero_eq_constantCoeff,higherCusp,series_zero,hx]
    | succ k =>
      have he := ih k (Nat.lt_succ_self k) (n+1)
      rw [higherCusp_next P g hg r m hp,map_add,coeff_derivative,coeff_mul] at he
      have hz : (∑ p ∈ Finset.HasAntidiagonal.antidiagonal k,
          (PowerSeries.coeff p.1 ((((2*g-2 : ℕ) : PowerSeries ℝ) +
            ((n+1 : ℕ) : PowerSeries ℝ)) * b 0)) *
            PowerSeries.coeff p.2 (higherCusp P g r m n)) = 0 := by
        apply Finset.sum_eq_zero
        intro p hp
        have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
        rw [ih p.2 (by omega) n,mul_zero]
      rw [hz,add_zero] at he
      exact (mul_eq_zero.mp he).resolve_right (by positivity)

theorem multiplicity_cancel {m : ℕ} (i : Fin m)
    (hp : series P g [i.val + 2] (m - (i.val + 1)) = 0) :
    ∑ l ∈ backgrounds m,
      Polynomial.C (Polynomial.C (l i : ℝ)) * term P g l = 0 := by
  apply eval_injective
  rw [map_sum,map_zero]
  suffices (∑ l ∈ backgrounds m,
      evalXY (Polynomial.C (Polynomial.C (l i : ℝ)) * term P g l)) =
      PowerSeries.X ^ m * b i.val * series P g [i.val + 2] (m - (i.val + 1)) by
    rw [this,hp,mul_zero]
  rw [← pick_original P g [] i,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l hl
  rw [map_mul,evalXY_C_C,term,map_mul,evalXY_C_C,map_prod]
  have hw : (∏ j, evalXY (atomPoly j.val (l j))) = PowerSeries.X ^ m * Bessel.weight l := by
    rw [weight_scaled hl]
    apply Finset.prod_congr rfl
    intro j _
    rw [atomPoly,map_mul,evalXY_C_C,map_pow,eval_kernel,scaledAtom,mul_comm]
  rw [hw,map_natCast,List.nil_append]
  linear_combination PowerSeries.X ^ m * C (signed P g (backgroundDegrees l)) * picked_eq l i

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Universal
