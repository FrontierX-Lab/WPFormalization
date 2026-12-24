import Papers.WP.Proof.External.Classical.ActualLinearDenominatorReduction

/-! A regular coefficient pair defines a prime linear hypersurface over any domain. -/

noncomputable section
set_option autoImplicit false

open Polynomial

namespace WP.NefFoundations.Hyperplane

variable {R : Type} [CommRing R] [IsDomain R] {a b : R}

omit [IsDomain R] in
theorem RegularMod.pow (h : RegularMod a b) (n : ℕ) : RegularMod a (b ^ n) := by
  intro c hc
  induction n with
  | zero => simpa using hc
  | succ n ih =>
    rw [pow_succ', mul_assoc] at hc
    exact ih (h _ hc)

/-- The equation alone gives the entire kernel at its fractional root,
even when the leading coefficient is not a unit. -/
theorem linear_evaluation_kernel (ha : a ≠ 0) (h : RegularMod a b)
    {K : Type} [Field K] [Algebra R K] (hi : Function.Injective (algebraMap R K))
    (u : K) (hu : algebraMap R K a * u + algebraMap R K b = 0) :
    RingHom.ker (aeval u : R[X] →ₐ[R] K) = Ideal.span {C a * Polynomial.X + C b} := by
  have he : aeval u (C a * Polynomial.X + C b) = 0 := by
    rw [map_add, map_mul, aeval_C, aeval_C, aeval_X]
    exact hu
  apply le_antisymm
  · intro p hp
    change aeval u p = 0 at hp
    obtain ⟨n, r, q, hq⟩ := linear_reduction a b p
    have hq' := congrArg (aeval u) hq
    simp only [map_mul, hp, mul_zero, map_add, aeval_C, he, zero_mul, add_zero] at hq'
    have hr : r = 0 := hi (hq'.symm.trans (map_zero _).symm)
    rw [hr, map_zero, zero_add] at hq
    exact Ideal.mem_span_singleton.mpr ((h.linear_cancel ha).pow n p ⟨q, hq⟩)
  exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr he)

/-- No normality of the domain or unique factorization is required. -/
theorem prime_linear_ideal (ha : a ≠ 0) (h : RegularMod a b) :
    (Ideal.span {C a * Polynomial.X + C b}).IsPrime := by
  let j := algebraMap R (FractionRing R)
  have hi : Function.Injective j := IsFractionRing.injective R _
  have hn : j a ≠ 0 := (map_ne_zero_iff _ hi).mpr ha
  have hu : j a * (-j b / j a) + j b = 0 := by
    rw [mul_div_cancel₀ _ hn, neg_add_cancel]
  rw [← linear_evaluation_kernel ha h hi _ hu]
  exact RingHom.ker_isPrime _

end WP.NefFoundations.Hyperplane
