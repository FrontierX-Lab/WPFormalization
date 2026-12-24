import Mathlib.RingTheory.GradedAlgebra.HomogeneousLocalization

/-! High-degree scalar extension determines the affine charts of the original section Proj. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open HomogeneousLocalization

namespace WP.AlgebraicGeometry

variable {R S A B : Type} [CommRing R] [CommRing S] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra S B]
    {G : ℕ → Submodule R A} {H : ℕ → Submodule S B} [GradedRing G] [GradedRing H]

/-- A graded homomorphism that is bijective in sufficiently high degrees is
bijective on homogeneous fractions with any positive-degree denominator. -/
theorem homogeneousLocalization_map_bijective_of_eventuallyBijective
    (f : G →+*ᵍ H) (N : ℕ)
    (hHigh : ∀ n, N ≤ n → Function.Bijective
      (fun x : G n => (⟨f x, f.map_mem x.property⟩ : H n)))
    {d : ℕ} {s : A} (hd : 0 < d) (hs : s ∈ G d) :
    Function.Bijective (Away.map f s) := by
  constructor
  · intro x y h
    obtain ⟨i, a, ha, rfl⟩ := Away.mk_surjective G hs x
    obtain ⟨j, b, hb, rfl⟩ := Away.mk_surjective G hs y
    have hval := congrArg HomogeneousLocalization.val h
    simp only [Away.map_mk, Away.val_mk, Localization.mk_eq_mk_iff,
      Localization.r_iff_exists] at hval
    obtain ⟨⟨_, k, rfl⟩, hk⟩ := hval
    change (f s) ^ k * ((f s) ^ j * f a) = (f s) ^ k * ((f s) ^ i * f b) at hk
    let n := (N + (k + (j + i))) • d
    have hn : N ≤ n := by
      change N ≤ (N + (k + (j + i))) * d
      exact (Nat.le_add_right N _).trans (Nat.le_mul_of_pos_right _ hd)
    have ha' : s ^ N * (s ^ k * (s ^ j * a)) ∈ G n := by
      change _ ∈ G ((N + (k + (j + i))) • d)
      simp only [add_nsmul]
      exact SetLike.mul_mem_graded (SetLike.pow_mem_graded N hs)
        (SetLike.mul_mem_graded (SetLike.pow_mem_graded k hs)
          (SetLike.mul_mem_graded (SetLike.pow_mem_graded j hs) ha))
    have hb' : s ^ N * (s ^ k * (s ^ i * b)) ∈ G n := by
      change _ ∈ G ((N + (k + (j + i))) • d)
      rw [Nat.add_comm j i]
      simp only [add_nsmul]
      exact SetLike.mul_mem_graded (SetLike.pow_mem_graded N hs)
        (SetLike.mul_mem_graded (SetLike.pow_mem_graded k hs)
          (SetLike.mul_mem_graded (SetLike.pow_mem_graded i hs) hb))
    have hLift := (hHigh n hn).1 (a₁ := ⟨_, ha'⟩) (a₂ := ⟨_, hb'⟩) (by
      apply Subtype.ext
      change f (s ^ N * (s ^ k * (s ^ j * a))) = f (s ^ N * (s ^ k * (s ^ i * b)))
      simp only [map_mul, map_pow]
      exact congrArg (fun z => (f s) ^ N * z) hk)
    apply HomogeneousLocalization.val_injective
    simp only [Away.val_mk, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    refine ⟨⟨s ^ (N + k), ⟨N + k, rfl⟩⟩, ?_⟩
    change s ^ (N + k) * (s ^ j * a) = s ^ (N + k) * (s ^ i * b)
    rw [pow_add]
    simpa only [mul_assoc] using
      congrArg (fun z : G n => (z : A)) hLift
  · intro x
    obtain ⟨i, b, hb, rfl⟩ := Away.mk_surjective H (f.map_mem hs) x
    let n := (i + N) • d
    have hn : N ≤ n := by
      change N ≤ (i + N) * d
      exact (Nat.le_add_left N i).trans (Nat.le_mul_of_pos_right _ hd)
    let b' : H n := ⟨b * (f s) ^ N, by
      change _ ∈ H ((i + N) • d)
      rw [add_nsmul]
      exact SetLike.mul_mem_graded hb (SetLike.pow_mem_graded N (f.map_mem hs))⟩
    obtain ⟨a, ha⟩ := (hHigh n hn).2 b'
    have hfa : f (a : A) = b * (f s) ^ N := congrArg (fun z : H n => (z : B)) ha
    refine ⟨Away.mk G hs (i + N) a a.property, ?_⟩
    apply HomogeneousLocalization.val_injective
    simp only [Away.map_mk, Away.val_mk, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    refine ⟨1, ?_⟩
    change 1 * ((f s) ^ i * f a) = 1 * ((f s) ^ (i + N) * b)
    rw [hfa, pow_add]
    ac_rfl

end WP.AlgebraicGeometry
