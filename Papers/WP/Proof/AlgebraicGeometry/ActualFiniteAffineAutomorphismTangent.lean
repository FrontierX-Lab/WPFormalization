import Mathlib.Algebra.DualNumber
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.Tactic.LinearCombination

/-! Infinitesimal rigidity at the identity of a finite-valued affine
automorphism functor in characteristic zero. The argument uses translation
of a tangent vector to the universal point, including nilpotent coefficients. -/

noncomputable section
set_option autoImplicit false

open TrivSqZeroExt
open scoped DualNumber

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K A : Type} [Field K] [CommRing A] [Algebra K A]

private theorem nilpotent_of_all_points [IsAlgClosed K] [Algebra.FiniteType K A]
    (x : A) (h : ∀ p : A →ₐ[K] K, p x = 0) : IsNilpotent x := by
  let : IsJacobsonRing A := isJacobsonRing_of_finiteType (A := K)
  have hx : x ∈ (⊥ : Ideal A).radical := by
    rw [Ideal.radical_eq_jacobson]
    apply Ideal.mem_sInf.mpr
    rintro m ⟨_, hm⟩
    let : m.IsMaximal := hm
    let : Field (A ⧸ m) := Ideal.Quotient.field m
    let : Module.Finite K (A ⧸ m) := finite_of_finite_type_of_isJacobsonRing K _
    let φ : (A ⧸ m) →ₐ[K] K := IsAlgClosed.lift
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    apply φ.injective
    rw [map_zero]
    exact h (φ.comp (Ideal.Quotient.mkₐ K m))
  obtain ⟨n, hn⟩ := hx
  exact ⟨n, Ideal.mem_bot.mp hn⟩

section Displacement

variable (u : A →ₐ[K] A[ε]) (hu : ∀ a, (u a).fst = a)

private abbrev diff (a : A) := (u a).snd

include hu in
private theorem diff_mul (x y : A) :
    diff u (x * y) = x * diff u y + diff u x * y := by
  unfold diff
  rw [map_mul, DualNumber.snd_mul, hu, hu]

include hu in
private theorem diff_pow (x : A) (n : ℕ) :
    diff u (x ^ (n + 1)) = (n + 1 : A) * x ^ n * diff u x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ _ (n+1), diff_mul u hu, ih, pow_succ, Nat.cast_succ]
    ring

include hu in
private theorem nilpotent_displacement [CharZero K] (p : A →ₐ[K] K)
    (x : A) (hx : IsNilpotent x) : p (diff u x) = 0 := by
  have hz : diff u 0 = 0 := by simp [diff]
  by_contra hd
  have aux (n : ℕ) (z : A) (h : x ^ n * z = 0) : p z = 0 := by
    induction n generalizing z with
    | zero =>
      simp only [pow_zero, one_mul] at h
      rw [h, map_zero]
    | succ n ih =>
      have h' := congrArg (diff u) h
      rw [diff_mul u hu, diff_pow u hu, hz] at h'
      have hr : x ^ n * ((n + 1 : A) * diff u x * z ^ 2) = 0 := by
        linear_combination z * h' - diff u z * h
      have he := ih _ hr
      by_contra hne
      rw [map_mul, map_mul, map_add, map_natCast, map_one, map_pow] at he
      exact mul_ne_zero (mul_ne_zero (by exact_mod_cast Nat.succ_ne_zero n) hd)
        (pow_ne_zero 2 hne) he
  obtain ⟨n, hn⟩ := hx
  exact one_ne_zero ((map_one p).symm.trans (aux n 1 (by rw [hn, zero_mul])))

include hu in
/-- A first-order displacement of a whole affine scheme with finitely
many geometric points vanishes when evaluated at each of those points. -/
theorem actualFiniteAffineDisplacement_zero [CharZero K] [IsAlgClosed K]
    [Algebra.FiniteType K A] [Finite (A →ₐ[K] K)] (p : A →ₐ[K] K) (x : A) :
    p (u x).snd = 0 := by
  classical
  let S := (Set.finite_range (fun f : A →ₐ[K] K => f x)).toFinset.erase (p x)
  let a := x - algebraMap K A (p x)
  let b := ∏ c ∈ S, (x - algebraMap K A c)
  have hpa : p a = 0 := by simp [a]
  have hpb : p b ≠ 0 := by
    rw [show p b = ∏ c ∈ S, p (x - algebraMap K A c) from map_prod p _ _]
    refine Finset.prod_ne_zero_iff.mpr fun c hc => ?_
    rw [map_sub, AlgHom.commutes]
    exact sub_ne_zero.mpr (Finset.mem_erase.mp hc).1.symm
  have hnil : IsNilpotent (a * b) := by
    apply nilpotent_of_all_points (K := K)
    intro f
    rw [map_mul]
    by_cases he : f x = p x
    · simp [a, he]
    have hc : f x ∈ S :=
      Finset.mem_erase.mpr ⟨he, (Set.Finite.mem_toFinset _).mpr ⟨f,rfl⟩⟩
    have hf : f b = 0 := by
      rw [show f b = ∏ c ∈ S, f (x - algebraMap K A c) from map_prod f _ _]
      exact Finset.prod_eq_zero hc (by simp)
    rw [hf, mul_zero]
  have h := nilpotent_displacement u hu p (a*b) hnil
  have hd : diff u a = (u x).snd := by
    change (u (x - algebraMap K A (p x))).snd = _
    rw [map_sub, AlgHom.commutes, TrivSqZeroExt.snd_sub]
    exact sub_zero _
  rw [diff_mul u hu, map_add, map_mul, map_mul, hpa, zero_mul, zero_add, hd] at h
  exact (mul_eq_zero.mp h).resolve_right hpb

end Displacement

private def changeDual {B : Type} [CommRing B] [Algebra K B] (f : A →ₐ[K] B) :
    A[ε] →ₐ[K] B[ε] where
  toFun x := (f x.fst, f x.snd)
  map_zero' := TrivSqZeroExt.ext (map_zero f) (map_zero f)
  map_one' := TrivSqZeroExt.ext (map_one f) (map_zero f)
  map_add' x y := TrivSqZeroExt.ext (map_add f x.fst y.fst) (map_add f x.snd y.snd)
  map_mul' x y := TrivSqZeroExt.ext (map_mul f x.fst y.fst) (by
    change f (x.fst * y.snd + x.snd * y.fst) = f x.fst * f y.snd + f x.snd * f y.fst
    rw [map_add, map_mul, map_mul])
  commutes' k := TrivSqZeroExt.ext (f.commutes k) (map_zero f)

/-- A natural composition law on the points of an affine finite-type
scheme with finitely many geometric points has no nonconstant first-order
point reducing to its identity. Both identity laws are used on actual points. -/
theorem actualFiniteAffineAutomorphism_identity_tangent [CharZero K] [IsAlgClosed K]
    [Algebra.FiniteType K A] [Finite (A →ₐ[K] K)]
    (p : A →ₐ[K] K)
    (mul : ∀ (B : Type) [CommRing B] [Algebra K B],
      (A →ₐ[K] B) → (A →ₐ[K] B) → (A →ₐ[K] B))
    (hn : ∀ (B C : Type) [CommRing B] [CommRing C] [Algebra K B] [Algebra K C]
      (f : B →ₐ[K] C) (a b : A →ₐ[K] B),
      f.comp (mul B a b) = mul C (f.comp a) (f.comp b))
    (hl : ∀ (B : Type) [CommRing B] [Algebra K B] (a : A →ₐ[K] B),
      mul B ((Algebra.ofId K B).comp p) a = a)
    (hr : ∀ (B : Type) [CommRing B] [Algebra K B] (a : A →ₐ[K] B),
      mul B a ((Algebra.ofId K B).comp p) = a)
    (x : A →ₐ[K] K[ε]) (hx : ∀ a, (x a).fst = p a) :
    x = (Algebra.ofId K K[ε]).comp p := by
  let j := inlAlgHom K A A
  let y := (changeDual (Algebra.ofId K A)).comp x
  let u := mul A[ε] j y
  have hu : (fstHom K A A).comp u = AlgHom.id K A := by
    have hy : (fstHom K A A).comp y = (Algebra.ofId K A).comp p :=
      AlgHom.ext fun a => congrArg (algebraMap K A) (hx a)
    rw [show u = mul A[ε] j y from rfl, hn, hy, hr]
    rfl
  have h : (changeDual p).comp u = x := by
    have h₀ : (changeDual p).comp j = (Algebra.ofId K K[ε]).comp p :=
      AlgHom.ext fun a => TrivSqZeroExt.ext rfl (map_zero p)
    have h₁ : (changeDual p).comp y = x :=
      AlgHom.ext fun a => TrivSqZeroExt.ext (p.commutes (x a).fst) (p.commutes (x a).snd)
    rw [show u = mul A[ε] j y from rfl, hn, h₀, h₁, hl]
  apply AlgHom.ext
  intro a
  refine TrivSqZeroExt.ext (hx a) ?_
  rw [← h]
  exact actualFiniteAffineDisplacement_zero u (fun b => DFunLike.congr_fun hu b) p a

end WP.AlgebraicGeometry.MarkedCurves
