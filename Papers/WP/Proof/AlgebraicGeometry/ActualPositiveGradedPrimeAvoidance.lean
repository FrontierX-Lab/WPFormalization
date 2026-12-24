import Mathlib.Algebra.GradedMonoid
import Mathlib.RingTheory.Ideal.Prime
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Data.Set.Finite.Lattice

/-! Simultaneous positive-degree avoidance in a graded algebra over an infinite field. -/

set_option autoImplicit false

namespace WP.AlgebraicGeometry

variable {K B A : Type*} [Field K] [CommRing B] [CommRing A] [Algebra B A]
    (φ : K →+* B)

private theorem badScalars (I : Ideal A) (x y : A) (h : x ∉ I ∨ y ∉ I) :
    {c : K | x + φ c • y ∈ I}.Subsingleton := by
  intro a ha b hb
  by_contra ne
  have hm : φ (a - b) • y ∈ I := by
    rw [map_sub, sub_smul]
    have u := I.sub_mem (show x + φ a • y ∈ I from ha) (show x + φ b • y ∈ I from hb)
    rwa [add_sub_add_left_eq_sub] at u
  have hy : y ∈ I := by
    have hy' : φ ((a - b)⁻¹) • φ (a - b) • y ∈ I := by
      rw [Algebra.smul_def]
      exact I.mul_mem_left _ hm
    rwa [smul_smul, ← map_mul, inv_mul_cancel₀ (sub_ne_zero.mpr ne), map_one, one_smul] at hy'
  have hx : x ∈ I := by
    have ht : φ a • y ∈ I := by
      rw [Algebra.smul_def]
      exact I.mul_mem_left _ hy
    simpa only [add_sub_cancel_right] using I.sub_mem (show x + φ a • y ∈ I from ha) ht
  exact h.elim (fun he => he hx) (fun he => he hy)

variable [Infinite K] (G : ℕ → Submodule B A) [SetLike.GradedMonoid G]

include φ in
/-- A finite set of primes, each missing some positive homogeneous element, admits
one common homogeneous element of positive degree outside all the primes. -/
theorem exists_actualPositiveGradedPrimeAvoidance {ι : Type*} (I : ι → Ideal A)
    (prime : ∀ i, (I i).IsPrime)
    (good : ∀ i, ∃ d : ℕ, 0 < d ∧ ∃ x ∈ G d, x ∉ I i)
    (s : Set ι) (hs : s.Finite) :
    ∃ d : ℕ, 0 < d ∧ ∃ x ∈ G d, ∀ i ∈ s, x ∉ I i := by
  classical
  induction s, hs using Set.Finite.induction_on with
  | empty => exact ⟨1, Nat.one_pos, 0, (G 1).zero_mem, by simp⟩
  | @insert j s _ hs ih =>
    obtain ⟨d, hd, x, hx, h⟩ := ih
    obtain ⟨e, he, y, hy, hyj⟩ := good j
    have h₁ : x ^ e ∈ G (e * d) := by
      simpa only [Nat.nsmul_eq_mul] using SetLike.pow_mem_graded e hx
    have h₂ : y ^ d ∈ G (e * d) := by
      simpa only [Nat.nsmul_eq_mul, Nat.mul_comm d e] using SetLike.pow_mem_graded d hy
    let bad (i : ι) := {c : K | x ^ e + φ c • y ^ d ∈ I i}
    have hbad : (⋃ i ∈ insert j s, bad i).Finite := by
      apply (hs.insert j).biUnion
      intro i hi
      apply Set.Subsingleton.finite
      apply badScalars φ
      rcases Set.mem_insert_iff.mp hi with rfl | hi
      · exact Or.inr (fun hp => hyj (((prime _).pow_mem_iff_mem d hd).mp hp))
      · exact Or.inl (fun hp => h i hi (((prime i).pow_mem_iff_mem e he).mp hp))
    obtain ⟨c, hc⟩ := hbad.exists_notMem
    exact ⟨e * d, Nat.mul_pos he hd, _, (G _).add_mem h₁ ((G _).smul_mem (φ c) h₂),
      fun i hi hz => hc (Set.mem_biUnion hi hz)⟩

end WP.AlgebraicGeometry
