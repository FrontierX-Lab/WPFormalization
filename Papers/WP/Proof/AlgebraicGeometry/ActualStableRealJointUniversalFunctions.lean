import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinPrimitive
import Mathlib.RingTheory.PowerSeries.Derivative

/-! Characteristic kernels for the measured cusp equalities. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Bessel

open PowerSeries

def h : PowerSeries ℝ :=
  PowerSeries.mk fun r => (-1 : ℝ)^r / ((r.factorial : ℝ)^2)

def T (i : ℕ) : PowerSeries ℝ :=
  PowerSeries.mk fun r => (-1 : ℝ)^(i+r) / ((i+r+1).factorial * (r.factorial : ℝ))

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Bessel

end

/-! A characteristic along which string insertion becomes differentiation. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Bessel

open WP.External.TopPairing (insertionCoeff)
open PowerSeries

theorem h_zero : constantCoeff h = 1 := by
  simp [h,constantCoeff_mk]

theorem T_zero (i : ℕ) : constantCoeff (T i) = insertionCoeff i := by
  simp [T,constantCoeff_mk,insertionCoeff,pow_add]

theorem h_deriv : derivative h = -T 0 := by
  apply PowerSeries.ext
  intro n
  rw [coeff_derivative,map_neg,h,T,coeff_mk,coeff_mk,zero_add,Nat.factorial_succ,
    Nat.cast_mul,Nat.cast_add,Nat.cast_one,pow_succ]
  field_simp

theorem T_deriv (i : ℕ) : derivative (T i) = T (i + 1) := by
  apply PowerSeries.ext
  intro n
  rw [coeff_derivative,T,T,coeff_mk,coeff_mk,show i + (n+1) = i+1+n by omega,
    Nat.factorial_succ n,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  field_simp

def b (i : ℕ) : PowerSeries ℝ := T i * h⁻¹

theorem h_ne : h ≠ 0 := by
  intro hz
  have := h_zero
  rw [hz,map_zero] at this
  exact zero_ne_one this

theorem h_b (i : ℕ) : h * b i = T i := by
  rw [b,mul_left_comm,PowerSeries.mul_inv_cancel h (by rw [h_zero]; norm_num),mul_one]

theorem b_zero (i : ℕ) : constantCoeff (b i) = insertionCoeff i := by
  have e := congrArg constantCoeff (h_b i)
  rwa [map_mul,h_zero,one_mul,T_zero] at e

theorem product_derivative (u v : PowerSeries ℝ) :
    derivative (u * v) = u * derivative v + v * derivative u :=
  derivative.leibniz u v

theorem b_deriv (i : ℕ) : derivative (b i) = b (i+1) + b 0 * b i := by
  have e := congrArg (fun z => derivative z) (h_b i)
  change derivative (h * b i) = derivative (T i) at e
  rw [product_derivative,T_deriv,h_deriv] at e
  apply mul_left_cancel₀ h_ne
  rw [mul_add,← mul_assoc h,h_b,h_b]
  linear_combination e

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Bessel

end

/-! Finite background weights and one selected insertion on the characteristic. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Bessel

open WP.External.TopPairing (insertionCoeff)
open PowerSeries

def atom (i k : ℕ) : PowerSeries ℝ := b i ^ k * C (1 / (k.factorial : ℝ))

theorem atom_zero (i : ℕ) : atom i 0 = 1 := by
  simp [atom]

theorem atom_succ (i k : ℕ) : ((k+1 : ℕ) : PowerSeries ℝ) * atom i (k+1) = b i * atom i k := by
  have he : (((k+1 : ℕ) : ℝ)) * (1 / ((k+1).factorial : ℝ)) = 1 / (k.factorial : ℝ) := by
    rw [Nat.factorial_succ,Nat.cast_mul]
    field_simp
  rw [atom,atom,pow_succ,← he,map_mul,map_natCast]
  ring

theorem atom_deriv (i k : ℕ) : derivative (atom i k) =
    if 0 < k then derivative (b i) * atom i (k-1) else 0 := by
  cases k with
  | zero => simp [atom_zero]
  | succ k =>
    have he : (((k+1 : ℕ) : ℝ)) * (1 / ((k+1).factorial : ℝ)) = 1 / (k.factorial : ℝ) := by
      rw [Nat.factorial_succ,Nat.cast_mul]
      field_simp
    rw [ite_eq_left (Nat.succ_pos _),Nat.add_sub_cancel,atom,atom,product_derivative,
      derivative_pow,derivative_C,Nat.add_sub_cancel,← he,map_mul,map_natCast]
    ring

variable {N : ℕ} (l : Fin N → ℕ) (i : Fin N)

def weight (l : Fin N → ℕ) := ∏ i, atom i.val (l i)

def dropOne (l : Fin N → ℕ) (i : Fin N) := Function.update l i (l i - 1)

def picked (l : Fin N → ℕ) (i : Fin N) : PowerSeries ℝ :=
  if 0 < l i then weight (dropOne l i) else 0

theorem weight_zero : constantCoeff (weight l) = KMZ.mass l := by
  simp [weight,atom,KMZ.mass,map_prod,b_zero,div_eq_mul_inv]

theorem weight_update :
    weight (dropOne l i) =
      atom i.val (l i - 1) * ∏ j ∈ Finset.univ.erase i, atom j.val (l j) := by
  rw [weight,← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),dropOne,
    Function.update_self]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]

theorem picked_eq : (l i : PowerSeries ℝ) * weight l = b i.val * picked l i := by
  by_cases hi : 0 < l i
  · rw [picked,ite_eq_left hi,weight_update,weight,← Finset.mul_prod_erase Finset.univ _
      (Finset.mem_univ i),← mul_assoc,← mul_assoc]
    congr 1
    exact (show ∀ k : ℕ, 0 < k → (k : PowerSeries ℝ) * atom i.val k =
      b i.val * atom i.val (k-1) by
        rintro (_|k) h
        · omega
        exact atom_succ i.val k) (l i) hi
  simp [picked,show l i = 0 by omega]

private theorem deriv_product (s : Finset (Fin N)) (f : Fin N → PowerSeries ℝ) :
    derivative (∏ j ∈ s, f j) =
      ∑ j ∈ s, derivative (f j) * ∏ a ∈ s.erase j, f a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, product_derivative, ih, Finset.sum_insert hi,
      Finset.erase_insert hi, add_comm, mul_comm (∏ j ∈ s, f j), Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    have hji : j ≠ i := by rintro rfl; contradiction
    rw [Finset.erase_insert_of_ne hji.symm, Finset.prod_insert (by simp [hi])]
    ring

theorem weight_deriv : derivative (weight l) = ∑ i, derivative (b i.val) * picked l i := by
  rw [weight,deriv_product]
  apply Finset.sum_congr rfl
  intro j _
  rw [atom_deriv,picked]
  split
  · rw [weight_update,mul_assoc]
  simp

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Bessel

end

/-! Selecting an insertion lowers the background degree by its weight. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Bessel

open WP.External.TopPairing (insertionCoeff)
open PowerSeries

variable {N : ℕ}

theorem weight_extend (s : ℕ) (l : Fin N → ℕ) :
    weight (zeroExtendBackground s l) = weight l := by
  unfold weight
  rw [Fin.prod_univ_add]
  have hr : (∏ i : Fin s, atom (Fin.natAdd N i).val
      (zeroExtendBackground s l (Fin.natAdd N i))) = 1 := by
    apply Finset.prod_eq_one
    intro i _
    simp [zeroExtendBackground,show ¬ N + i.val < N by omega,atom_zero]
  rw [hr,mul_one]
  apply Finset.prod_congr rfl
  intro i _
  simp [zeroExtendBackground]

theorem extend_sum (k s : ℕ) (F : (Fin (k + s) → ℕ) → PowerSeries ℝ) :
    (∑ l ∈ backgroundVectors (k + s) (k + s) k, F l) =
      ∑ l ∈ backgrounds k, F (zeroExtendBackground s l) := by
  have hk : k ≤ k + s := by omega
  symm
  apply Finset.sum_bij (fun l _ => zeroExtendBackground s l)
  · intro l hl
    apply (mem_backgroundVectors_iff _ _ k hk _).mpr
    rw [background_degree_zeroExtend, (mem_backgrounds_iff k l).mp hl]
  · intro l _ j _ he
    funext i
    have hi := congrFun he (Fin.castAdd s i)
    simpa [zeroExtendBackground] using hi
  · intro l hl
    let j : Fin k → ℕ := fun i => l (Fin.castAdd s i)
    have he : zeroExtendBackground s j = l := by
      funext i
      by_cases hi : i.val < k
      · have hcast : Fin.castAdd s (⟨i.val, hi⟩ : Fin k) = i := by apply Fin.ext; rfl
        simp [zeroExtendBackground, hi, j, hcast]
      · have hz : l i = 0 := background_zero_of_ge hk l hl i (by omega)
        simp [zeroExtendBackground, hi, hz]
    have hj : j ∈ backgrounds k := by
      apply (mem_backgrounds_iff k j).mpr
      rw [← background_degree_zeroExtend s j, he]
      exact (mem_backgroundVectors_iff _ _ k hk l).mp hl
    exact ⟨j, hj, he⟩
  · intro _ _
    rfl

theorem pick_sum (i : Fin N) (F : (Fin N → ℕ) → PowerSeries ℝ) :
    (∑ l ∈ backgrounds N, F (dropOne l i) * picked l i) =
      ∑ l ∈ backgroundVectors N N (N-(i.val+1)), F l * weight l := by
  let s := (backgrounds N).filter fun l => 0 < l i
  have hs : (∑ l ∈ backgrounds N, F (dropOne l i) * picked l i) =
      ∑ l ∈ s, F (dropOne l i) * weight (dropOne l i) := by
    simp [s,Finset.sum_filter,picked,mul_ite]
  rw [hs]
  symm
  apply Finset.sum_bij (fun l _ => Function.update l i (l i+1))
  · intro l hl
    refine Finset.mem_filter.mpr ⟨(mem_backgrounds_iff _ _).mpr ?_, by simp⟩
    rw [background_degree_update,
      (mem_backgroundVectors_iff _ _ _ (Nat.sub_le _ _) l).mp hl]
    simp only [mul_one]
    omega
  · intro l _ j _ he
    simpa [dropOne,update_raise_lower] using congrArg (fun y => dropOne y i) he
  · intro l hl
    obtain ⟨hl, hpos⟩ := Finset.mem_filter.mp hl
    let j := dropOne l i
    have he : Function.update j i (j i+1) = l := update_lower_raise l i hpos
    have hdeg := background_degree_update j i 1
    rw [he, (mem_backgrounds_iff N l).mp hl,mul_one] at hdeg
    refine ⟨j, (mem_backgroundVectors_iff _ _ _ (Nat.sub_le _ _) _).mpr ?_, he⟩
    omega
  · intro l _
    rw [dropOne,update_raise_lower]

variable (P : PsiTheory)

def series (d : List ℕ) (m : ℕ) : PowerSeries ℝ :=
  ∑ l ∈ backgrounds m, C (signed P 4 (d ++ backgroundDegrees l)) * weight l

theorem series_zero (d : List ℕ) (m : ℕ) :
    constantCoeff (series P d m) = mixedGap P 4 d m := by
  simp [series,mixedGap,map_sum,weight_zero]

theorem pick_series (d : List ℕ) (i : Fin N) :
    (∑ l ∈ backgrounds N,
      C (signed P 4 (d ++ backgroundDegrees (dropOne l i))) * picked l i) =
      series P d (N-(i.val+1)) := by
  rw [pick_sum i (fun l => C (signed P 4 (d ++ backgroundDegrees l)))]
  suffices ∀ k ≤ N, (∑ l ∈ backgroundVectors N N k,
      C (signed P 4 (d ++ backgroundDegrees l)) * weight l) = series P d k from
    this _ (Nat.sub_le _ _)
  intro k hk
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [extend_sum,series]
  apply Finset.sum_congr rfl
  intro l _
  rw [backgroundDegrees_zeroExtend,weight_extend]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Bessel

end

/-! An Euler recurrence for the coefficient kernels. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Universal

open Bessel (h h_deriv T_deriv product_derivative)
open PowerSeries

theorem T_one : PowerSeries.X * Bessel.T 1 = h - Bessel.T 0 := by
  apply PowerSeries.ext
  intro n
  cases n with
  | zero =>
    rw [coeff_zero_eq_constantCoeff,map_mul,constantCoeff_X,zero_mul,map_sub,
      Bessel.h_zero,Bessel.T_zero]
    norm_num [WP.External.TopPairing.insertionCoeff]
  | succ n =>
    rw [← pow_one (PowerSeries.X : PowerSeries ℝ),coeff_X_pow_mul,map_sub,
      Bessel.T,h,Bessel.T,coeff_mk,coeff_mk,coeff_mk,zero_add,add_comm 1 n,
      Nat.factorial_succ (n+1),Nat.factorial_succ n]
    push_cast
    field_simp
    ring

theorem T_step (i : ℕ) :
    PowerSeries.X * Bessel.T (i+2) = - Bessel.T i -
      ((i+2 : ℕ) : PowerSeries ℝ) * Bessel.T (i+1) := by
  induction i with
  | zero =>
    have e := congrArg (fun z => derivative z) T_one
    rw [product_derivative,derivative_X,T_deriv,map_sub,h_deriv,T_deriv] at e
    norm_num at e ⊢
    linear_combination e
  | succ i ih =>
    have hz : derivative ((i+2 : ℕ) : PowerSeries ℝ) = 0 := by
      rw [← map_natCast (C : ℝ →+* PowerSeries ℝ),derivative_C]
    have e := congrArg (fun z => derivative z) ih
    rw [product_derivative,derivative_X,T_deriv,map_sub,map_neg,T_deriv,
      product_derivative,hz,T_deriv] at e
    push_cast at e ⊢
    linear_combination e

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Universal

end

/-! Relations between successive normalized Bessel functions. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Universal

open PowerSeries

open Bessel

theorem b_one : b 0 + PowerSeries.X * b 1 = 1 := by
  apply mul_left_cancel₀ h_ne
  rw [mul_add, mul_left_comm h PowerSeries.X, h_b, h_b, T_one, mul_one]
  ring

theorem b_step (i : ℕ) : PowerSeries.X * b (i+2) =
    -b i - ((i+2 : ℕ) : PowerSeries ℝ) * b (i+1) := by
  apply mul_left_cancel₀ h_ne
  rw [mul_left_comm h PowerSeries.X, h_b, T_step, mul_sub, mul_neg, h_b,
    mul_left_comm h, h_b]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Universal

end
