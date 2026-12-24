import Mathlib.Algebra.DualNumber
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Finiteness.Nakayama
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.Tactic.Ring

/-! A finite-type geometric affine diagonal with finitely many points
and injective dual-number reduction is a product of copies of the field. -/

noncomputable section
set_option autoImplicit false

open TrivSqZeroExt
open scoped DualNumber

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K A : Type} [Field K] [CommRing A] [Algebra K A]

private abbrev idealAt (p : A →ₐ[K] K) := RingHom.ker p.toRingHom

section Differential
variable (p : A →ₐ[K] K)
private abbrev J := idealAt p * idealAt p
private abbrev subValue (x : A) := x - algebraMap K A (p x)
private abbrev proj := Ideal.Quotient.mkₐ K (J p)

private theorem memIdeal (x : A) : subValue p x ∈ idealAt p := by
  change p (x - algebraMap K A (p x)) = 0
  rw [map_sub, AlgHom.commutes, Algebra.algebraMap_self_apply, sub_self]

private theorem linearTerm (x y : A) :
    proj p (subValue p (x * y)) =
      p x • proj p (subValue p y) + p y • proj p (subValue p x) := by
  rw [← map_smul, ← map_smul, ← map_add, ← sub_eq_zero, ← map_sub]
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  have h : subValue p (x * y) - (p x • subValue p y + p y • subValue p x) =
      subValue p x * subValue p y := by
    simp only [subValue, Algebra.smul_def, map_mul]
    ring
  rw [h]
  exact Ideal.mul_mem_mul (memIdeal p x) (memIdeal p y)

private def pointLift (f : Module.Dual K (A ⧸ J p)) : A →ₐ[K] K[ε] where
  toFun x := (p x, f (proj p (subValue p x)))
  map_zero' := TrivSqZeroExt.ext (map_zero p) (by simp [subValue])
  map_one' := TrivSqZeroExt.ext (map_one p) (by simp [subValue])
  map_add' x y := TrivSqZeroExt.ext (map_add p x y) (by
    change f (proj p (subValue p (x + y))) =
      f (proj p (subValue p x)) + f (proj p (subValue p y))
    simp only [subValue, map_add, add_sub_add_comm])
  map_mul' x y := TrivSqZeroExt.ext (map_mul p x y) (by
    change f (proj p (subValue p (x * y))) =
      p x * f (proj p (subValue p y)) + f (proj p (subValue p x)) * p y
    rw [linearTerm, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm (p y)])
  commutes' k := TrivSqZeroExt.ext (p.commutes k) (by
    change f (proj p (subValue p (algebraMap K A k))) = 0
    simp [subValue])

end Differential

variable (h : Function.Injective (fun a : A →ₐ[K] K[ε] => (fstHom K K K).comp a))

include h in
private theorem squareAt (p : A →ₐ[K] K) : idealAt p ≤ idealAt p * idealAt p := by
  intro x hx
  change p x = 0 at hx
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  apply (Module.forall_dual_apply_eq_zero_iff K _).mp
  intro f
  have he : pointLift p f = (Algebra.ofId K K[ε]).comp p := h rfl
  have hs := congrArg TrivSqZeroExt.snd (DFunLike.congr_fun he x)
  change f (proj p (subValue p x)) = 0 at hs
  rwa [subValue, hx, map_zero, sub_zero] at hs

variable [Algebra.FiniteType K A]

include h in
private theorem separator (p : A →ₐ[K] K) :
    ∃ e : A, p e = 1 ∧ ∀ x, p x = 0 → e * x = 0 := by
  let : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing K A
  obtain ⟨e, he, hs⟩ :=
    Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul
      (idealAt p) (idealAt p) (IsNoetherian.noetherian _) (squareAt h p)
  change p (e - 1) = 0 at he
  rw [map_sub, map_one, sub_eq_zero] at he
  exact ⟨e, he, hs⟩

variable [IsAlgClosed K]

private theorem isUnit_of_values (a : A) (ha : ∀ p : A →ₐ[K] K, p a = 1) : IsUnit a := by
  by_contra hu
  obtain ⟨m, hm, ham⟩ := exists_max_ideal_of_mem_nonunits (a := a) hu
  let : m.IsMaximal := hm
  let : Field (A ⧸ m) := Ideal.Quotient.field m
  let : Module.Finite K (A ⧸ m) := finite_of_finite_type_of_isJacobsonRing K _
  let f : (A ⧸ m) →ₐ[K] K := IsAlgClosed.lift
  have he := ha (f.comp (Ideal.Quotient.mkₐ K m))
  change f (Ideal.Quotient.mk m a) = 1 at he
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr ham, map_zero] at he
  exact zero_ne_one he

include h in
/-- Evaluation on the actual geometric points identifies the coordinate
algebra with their full function algebra, including the empty case. -/
theorem actualFiniteAffineDiagonal_evaluation_bijective [Finite (A →ₐ[K] K)] :
    Function.Bijective (fun x : A => fun p : A →ₐ[K] K => p x) := by
  classical
  let := Fintype.ofFinite (A →ₐ[K] K)
  choose e he hs using separator h
  have off (p q : A →ₐ[K] K) (hqp : q ≠ p) : p (e q) = 0 := by
    by_contra hne
    apply hqp
    apply AlgHom.ext
    intro a
    have hr := congrArg p (hs q (subValue q a) (memIdeal q a))
    rw [map_mul, map_zero, subValue, map_sub, AlgHom.commutes,
      Algebra.algebraMap_self_apply] at hr
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hr).resolve_left hne)).symm
  have hu : IsUnit (∑ q, e q) := by
    apply isUnit_of_values (K := K)
    intro p
    rw [map_sum, Fintype.sum_eq_single p (fun q hqp => off p q hqp), he]
  constructor
  · intro x y hxy
    apply sub_eq_zero.mp
    apply hu.mul_left_cancel
    rw [mul_zero, Finset.sum_mul]
    exact Finset.sum_eq_zero fun p _ => hs p _ ((map_sub p x y).trans
      (sub_eq_zero.mpr (congrFun hxy p)))
  · intro v
    refine ⟨∑ p, algebraMap K A (v p) * e p, ?_⟩
    funext p
    change p (∑ q, algebraMap K A (v q) * e q) = v p
    rw [map_sum, Fintype.sum_eq_single p, map_mul, he, mul_one, AlgHom.commutes]
    · rfl
    · intro q hqp
      rw [map_mul, off p q hqp, mul_zero]

end WP.AlgebraicGeometry.MarkedCurves
