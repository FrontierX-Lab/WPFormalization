import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFullInclusionMixed

/-! Expansion of finite products with disjoint section corrections. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Collision

open WP.External.TopPairing Pieces


open Function
variable {n : ℕ} {B C : Type} [CommRing B] [CommRing C]

def lower (d : Fin n → ℕ) (i : Fin n) : Fin n → ℕ := update d i (d i - 1)

private theorem power (a b e : C) (h : a = b + e) (he : e * a = 0) (k : ℕ) :
    a ^ k = b ^ k + if k = 0 then 0 else e * b ^ (k - 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,ih,add_mul]
    have hz : (if k = 0 then 0 else e * b ^ (k - 1)) * a = 0 := by
      split
      · exact zero_mul _
      rw [mul_right_comm, he, zero_mul]
    rw [hz,add_zero,h,pow_succ, mul_add, mul_comm (b ^ k) e]
    simp

variable (f : B →+* C) (p : Fin n → B) (q e : Fin n → C)
    (he : ∀ i, q i = f (p i) + e i) (hs : ∀ i, e i * q i = 0)
    (hd : ∀ i j, i ≠ j → e i * e j = 0) (d : Fin n → ℕ)

include he hs hd in
theorem expansion (t : Finset (Fin n)) :
    ∏ i ∈ t, q i ^ d i = f (∏ i ∈ t, p i ^ d i) +
      ∑ i ∈ t, if d i = 0 then 0 else e i * f (∏ j ∈ t, p j ^ lower d i j) := by
  induction t using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    rw [Finset.prod_insert hi,ih,Finset.prod_insert hi,map_mul,map_pow,
      Finset.sum_insert hi, mul_add, power _ _ _ (he i) (hs i),add_mul,add_assoc,
      Finset.mul_sum]
    congr 1
    congr 1
    · split
      · exact zero_mul _
      have hh : ∏ j ∈ t, p j ^ lower d i j = ∏ j ∈ t, p j ^ d j := by
        apply Finset.prod_congr rfl
        intro j hj
        have hji : j ≠ i := by rintro rfl; exact hi hj
        rw [lower,update_of_ne hji]
      rw [Finset.prod_insert hi,hh,lower,update_self,map_mul,map_pow,mul_assoc]
    apply Finset.sum_congr rfl
    intro j hj
    have hij : i ≠ j := by rintro rfl; exact hi hj
    by_cases hzj : d j = 0
    · rw [ite_eq_left hzj,ite_eq_left hzj,mul_zero]
    rw [ite_eq_right hzj,ite_eq_right hzj,Finset.prod_insert hi, lower,
      update_of_ne hij,map_mul,map_pow,
      ← mul_assoc, add_mul]
    have hz : (if d i = 0 then 0 else e i * f (p i) ^ (d i - 1)) * e j = 0 := by
      split
      · exact zero_mul _
      rw [mul_right_comm,hd i j hij,zero_mul]
    rw [hz, add_zero, mul_comm _ (e j), mul_assoc]

def prepend (k : ℕ) (d : Fin n → ℕ) : Fin (n + 1) → ℕ :=
  Fin.cons (α := fun _ => ℕ) k d

variable (r : Fin (n + 1) → C)
  (h₁ : ∀ i : Fin n, r i.succ = f (p i) + e i)
  (h₂ : ∀ i : Fin n, e i * r i.succ = 0)
  (T : B →+ ℝ) (U : C →+ ℝ)

include h₁ h₂ hd

theorem string_algebra (h₀ : ∀ x, U (f x) = 0)
    (hc : ∀ i x, U (e i * f x) = T x) :
    U (FullInclusion.product r (prepend 0 d)) =
      ∑ i, if d i = 0 then 0 else T (FullInclusion.product p (lower d i)) := by
  unfold FullInclusion.product prepend
  rw [Fin.prod_univ_succ, Fin.cons_zero,pow_zero,one_mul]
  simp only [Fin.cons_succ]
  rw [expansion f p (fun i => r i.succ) e h₁ h₂ hd d,map_add,h₀,zero_add,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  split
  · exact map_zero U
  exact hc i _

theorem dilaton_algebra (h₃ : ∀ i, r 0 * e i = 0)
    (c : ℝ) (hc : ∀ x, U (r 0 * f x) = c * T x) :
    U (FullInclusion.product r (prepend 1 d)) = c * T (FullInclusion.product p d) := by
  unfold FullInclusion.product prepend
  rw [Fin.prod_univ_succ, Fin.cons_zero,pow_one]
  simp only [Fin.cons_succ]
  rw [expansion f p (fun i => r i.succ) e h₁ h₂ hd d,mul_add,map_add,hc,Finset.mul_sum]
  have hz (i : Fin n) :
      r 0 * (if d i = 0 then 0 else e i * f (∏ j, p j ^ lower d i j)) = 0 := by
    split
    · exact mul_zero _
    rw [← mul_assoc,h₃,zero_mul]
  simp only [hz, Finset.sum_const_zero, map_zero,add_zero]

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Collision
