import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointUniversalFunctions

/-! Signed generating series in arbitrary genus, with insertions and dilaton. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Universal

open Bessel (b h h_deriv h_zero h_b b_deriv weight picked dropOne picked_eq weight_zero
  weight_deriv product_derivative weight_extend pick_sum extend_sum)
open PowerSeries

variable (P : PsiTheory) (g : ℕ) {N : ℕ}

def series (d : List ℕ) (m : ℕ) : PowerSeries ℝ :=
  ∑ l ∈ backgrounds m, C (signed P g (d ++ backgroundDegrees l)) * Bessel.weight l

theorem series_zero (d : List ℕ) (m : ℕ) :
    constantCoeff (series P g d m) = mixedGap P g d m := by
  simp [series,mixedGap,map_sum,weight_zero]

theorem pick_series (d : List ℕ) (i : Fin N) :
    (∑ l ∈ backgrounds N,
      C (signed P g (d ++ backgroundDegrees (dropOne l i))) * picked l i) =
      series P g d (N-(i.val+1)) := by
  rw [pick_sum i (fun l => C (signed P g (d ++ backgroundDegrees l)))]
  suffices ∀ k ≤ N, (∑ l ∈ backgroundVectors N N k,
      C (signed P g (d ++ backgroundDegrees l)) * Bessel.weight l) = series P g d k from
    this _ (Nat.sub_le _ _)
  intro k hk
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [extend_sum,series]
  apply Finset.sum_congr rfl
  intro l _
  rw [backgroundDegrees_zeroExtend,weight_extend]

theorem pick_original (d : List ℕ) (i : Fin N) :
    (∑ l ∈ backgrounds N, C (signed P g (d ++ backgroundDegrees l)) * picked l i) =
      series P g ((i.val + 2) :: d) (N-(i.val+1)) := by
  rw [← pick_series]
  apply Finset.sum_congr rfl
  intro l _
  by_cases hi : 0 < l i
  · have hp := ((background_cons_update_perm l i hi).symm.append_left d).trans List.perm_middle
    rw [signed,signed,defect_perm P g _ _ (hp.map Int.ofNat)]
    rfl
  simp [picked,hi]

theorem series_deriv (d : List ℕ) (N : ℕ) :
    derivative (series P g d N) = ∑ i : Fin N,
      derivative (b i.val) * series P g ((i.val + 2) :: d) (N-(i.val+1)) := by
  simp_rw [← pick_original P g d,Finset.mul_sum]
  rw [Finset.sum_comm,series,map_sum]
  apply Finset.sum_congr rfl
  intro l _
  rw [product_derivative,derivative_C,mul_zero,add_zero,weight_deriv,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem dilaton_term (hg : 3 ≤ g) (d : List ℕ) (l : Fin N → ℕ) :
    C (signed P g ((1 :: d) ++ backgroundDegrees l)) * Bessel.weight l =
      (((2*g-2 : ℕ) : PowerSeries ℝ) + (d.length : PowerSeries ℝ)) *
        (C (signed P g (d ++ backgroundDegrees l)) * Bessel.weight l) +
      ∑ i, b i.val * (C (signed P g (d ++ backgroundDegrees l)) * picked l i) := by
  have hs : Stable g ((d ++ backgroundDegrees l).map Int.ofNat).length := by
    unfold Stable
    omega
  have he : signed P g ((1 :: d) ++ backgroundDegrees l) =
      (((2*g-2 : ℕ) : ℝ) + (d.length : ℝ) + ∑ i, (l i : ℝ)) *
        signed P g (d ++ backgroundDegrees l) := by
    unfold signed
    rw [List.cons_append,List.map_cons]
    change defect P g (1 :: _) = _
    rw [defect_one P g _ hs,List.length_map,List.length_append,backgroundDegrees_length,
      Nat.cast_add,Nat.cast_sum,Nat.cast_sub (by omega : 2 ≤ 2*g),Nat.cast_mul,Nat.cast_ofNat]
    ring
  rw [he,map_mul,map_add,map_add,map_sum,map_natCast,add_mul,add_mul]
  congr 1
  · rw [map_natCast,mul_assoc]
  rw [Finset.sum_mul,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_natCast,mul_right_comm, picked_eq]
  ring

theorem series_dilaton (hg : 3 ≤ g) (d : List ℕ) (N : ℕ) :
    series P g (1 :: d) N = (((2*g-2 : ℕ) : PowerSeries ℝ) + (d.length : PowerSeries ℝ)) *
      series P g d N +
      ∑ i : Fin N, b i.val * series P g ((i.val + 2) :: d) (N-(i.val+1)) := by
  simp_rw [← pick_original P g d,Finset.mul_sum]
  rw [Finset.sum_comm,series,series,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun l _ => dilaton_term P g hg d l

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Universal

end

/-! The string equation along the characteristic in any genus at least three. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Universal

open Bessel (b h h_deriv h_zero h_b b_deriv weight picked dropOne picked_eq weight_zero
  weight_deriv product_derivative weight_extend pick_sum extend_sum)
open PowerSeries

variable (P : PsiTheory) (g : ℕ)

theorem puncture_term (hg : 3 ≤ g) (n : ℕ) {N : ℕ} (l : Fin N → ℕ) :
    signed P g (List.replicate (n+1) 0 ++ backgroundDegrees l) =
      ∑ i : Fin N, (l i : ℝ) * signed P g
        (((i.val+1) :: List.replicate n 0) ++ backgroundDegrees (dropOne l i)) := by
  let d := List.replicate n (0 : ℤ)
  have hs : Stable g d.length := by unfold Stable; omega
  have hm := defect_marked P g d hs l
  have hz : (∑ j ∈ Finset.range d.length,
      defect P g (d.set j (d[j]!-1) ++ (backgroundDegrees l).map Int.ofNat)) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    have hj' := Finset.mem_range.mp hj
    have he : d[j]! = 0 := by
      rw [getElem!_pos d j hj']
      exact List.getElem_replicate hj'
    apply defect_vanish P
    exact Or.inr (Or.inl ⟨_, List.mem_append_left _ (List.mem_set hj' _), by norm_num [he]⟩)
  rw [hz,zero_add] at hm
  simp only [signed,List.replicate_succ,List.cons_append,List.map_cons,List.map_append,
    List.map_replicate,dropOne]
  exact hm

theorem string_term (hg : 3 ≤ g) (n : ℕ) {N : ℕ} (l : Fin N → ℕ) :
    C (signed P g (List.replicate (n+1) 0 ++ backgroundDegrees l)) * Bessel.weight l =
      ∑ i : Fin N, b i.val * (C (signed P g
        (((i.val+1) :: List.replicate n 0) ++ backgroundDegrees (dropOne l i))) * picked l i) := by
  rw [puncture_term P g hg,map_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul,map_natCast,mul_right_comm,picked_eq]
  ring

theorem series_string (hg : 3 ≤ g) (n N : ℕ) :
    series P g (List.replicate (n+1) 0) N =
      ∑ i : Fin N, b i.val * series P g ((i.val + 1) :: List.replicate n 0) (N-(i.val+1)) := by
  simp_rw [← pick_series,Finset.mul_sum]
  rw [Finset.sum_comm,series]
  exact Finset.sum_congr rfl fun l _ => string_term P g hg n l

def cusp (n : ℕ) := series P g (List.replicate n 0) ((3*g-3)+n)

theorem cusp_next (hg : 3 ≤ g) (n : ℕ) : cusp P g (n+1) =
    derivative (cusp P g n) + (↑(2*g-2 : ℕ) + (n : PowerSeries ℝ)) * b 0 * cusp P g n := by
  rw [cusp,show (3*g-3) + (n+1) = (3*g-3) + n + 1 by omega,
    series_string P g hg,Fin.sum_univ_succ]
  simp only [Fin.val_zero,zero_add,Nat.add_sub_cancel,Fin.val_succ,Nat.add_sub_add_right]
  rw [series_dilaton P g hg,List.length_replicate,cusp,series_deriv]
  simp_rw [b_deriv,add_mul (b _),Finset.sum_add_distrib]
  rw [mul_add,Finset.mul_sum]
  simp only [mul_assoc]
  ring

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Universal

end

/-! All positive cusp volumes determine the characteristic in every genus from three. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Universal

open Bessel (b h h_deriv h_zero h_b b_deriv weight picked dropOne picked_eq weight_zero
  weight_deriv product_derivative weight_extend pick_sum extend_sum)
open PowerSeries

variable (P : PsiTheory) (g : ℕ)

theorem cusp_zero (hg : 3 ≤ g) {n : ℕ} (hn : 0 < n) : constantCoeff (cusp P g n) = 0 := by
  have hc := (mixed_iff P g (List.replicate n 0)).mpr
    (Cutting.actual_cusp_kappa P hn (by unfold Stable; omega))
  have he : deficit g (List.replicate n 0) = (3*g-3) + n := by
    simp [deficit,dimension]
    omega
  rw [cusp,series_zero,← he]
  exact hc

private def remainder : ℕ → PowerSeries ℝ
  | 0 => cusp P g 0 - C (constantCoeff (cusp P g 0)) * h ^ (2*g-2)
  | n+1 => cusp P g (n+1)

set_option maxRecDepth 4000 in
private theorem remainder_zero (hg : 3 ≤ g) (n : ℕ) : constantCoeff (remainder P g n) = 0 := by
  cases n with
  | zero => rw [remainder,map_sub,map_mul,map_pow,h_zero,constantCoeff_C,one_pow,mul_one,sub_self]
  | succ n => exact cusp_zero P g hg (Nat.succ_pos _)

theorem h_pow_deriv (n : ℕ) : derivative (h ^ n) = -(n : PowerSeries ℝ) * b 0 * h ^ n := by
  cases n with
  | zero => simp
  | succ n =>
    rw [derivative_pow,h_deriv,← h_b 0,Nat.add_sub_cancel,pow_succ]
    ring

private theorem remainder_next (hg : 3 ≤ g) (n : ℕ) : remainder P g (n+1) =
    derivative (remainder P g n) +
      (((2*g-2 : ℕ) : PowerSeries ℝ) + (n : PowerSeries ℝ)) *
      b 0 * remainder P g n := by
  cases n with
  | succ n => exact cusp_next P g hg (n+1)
  | zero =>
    rw [remainder,remainder,cusp_next P g hg,map_sub,product_derivative,derivative_C,
      h_pow_deriv]
    rw [Nat.cast_zero,add_zero]
    ring

private theorem remainder_coeff (hg : 3 ≤ g) (k n : ℕ) :
    PowerSeries.coeff k (remainder P g n) = 0 := by
  induction k using Nat.strong_induction_on generalizing n with
  | h k ih =>
    cases k with
    | zero => rw [coeff_zero_eq_constantCoeff,remainder_zero P g hg]
    | succ k =>
      have he := ih k (Nat.lt_succ_self k) (n+1)
      rw [remainder_next P g hg, map_add, coeff_derivative, coeff_mul] at he
      have hz : (∑ p ∈ Finset.HasAntidiagonal.antidiagonal k,
          (PowerSeries.coeff p.1 ((((2*g-2 : ℕ) : PowerSeries ℝ) + (n : PowerSeries ℝ)) * b 0)) *
            PowerSeries.coeff p.2 (remainder P g n)) = 0 := by
        apply Finset.sum_eq_zero
        intro p hp
        have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
        rw [ih p.2 (by omega) n,mul_zero]
      rw [hz,add_zero] at he
      exact (mul_eq_zero.mp he).resolve_right (by positivity)

theorem characteristic (hg : 3 ≤ g) : ∃ c : ℝ,
    (∑ l ∈ backgrounds (3*g-3), C (signed P g (backgroundDegrees l)) * Bessel.weight l) =
      C c * Bessel.h ^ (2*g-2) := by
  refine ⟨constantCoeff (cusp P g 0), ?_⟩
  have he : remainder P g 0 = 0 := by
    apply PowerSeries.ext
    intro n
    rw [remainder_coeff P g hg,map_zero]
  exact sub_eq_zero.mp he

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Universal

end
