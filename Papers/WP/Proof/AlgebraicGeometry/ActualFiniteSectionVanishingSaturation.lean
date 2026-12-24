import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Artinian.Module

/-! On a noetherian integral affine chart, large powers of a proper
ideal cease to meet any given finite-dimensional space of coefficients. -/

noncomputable section
set_option autoImplicit false

open scoped Pointwise

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K A V : Type} [Field K] [CommRing A] [Algebra K A] [IsDomain A]
  [IsNoetherianRing A] [AddCommGroup V] [Module K V] [Module.Finite K V]

/-- An injective actual coefficient map from a finite section space
has zero inverse image of every sufficiently high power of a proper ideal. -/
theorem exists_actualFiniteSectionVanishingSaturation (e : V →ₗ[K] A)
    (he : Function.Injective e) (I : Ideal A) (hI : I ≠ ⊤) :
    ∃ m : ℕ, ∀ d : ℕ, m ≤ d → ∀ s : V, e s ∈ I ^ d → s = 0 := by
  let U (d : ℕ) : Submodule K V := ((I ^ d : Ideal A).restrictScalars K).comap e
  let u : ℕ →o (Submodule K V)ᵒᵈ := ⟨U,
    fun _ _ h => Submodule.comap_mono (Submodule.restrictScalars_mono _ (Ideal.pow_le_pow_right h))⟩
  obtain ⟨m, hm⟩ := IsArtinian.monotone_stabilizes u
  refine ⟨m, fun d hd s hs => ?_⟩
  have hsd : s ∈ U d := hs
  have hEq : U m = U d := hm d hd
  have hsm : s ∈ U m := hEq.symm ▸ hsd
  have hf (n : ℕ) : e s ∈ I ^ n := by
    by_cases h : m ≤ n
    · have hEq : U m = U n := hm n h
      change s ∈ U n
      exact hEq ▸ hsm
    · exact (Ideal.pow_le_pow_right (Nat.le_of_not_ge h)) (show e s ∈ I ^ m from hsm)
  have hz : e s ∈ (⨅ n : ℕ, I ^ n : Ideal A) := (Ideal.mem_iInf).mpr hf
  rw [I.iInf_pow_eq_bot_of_isDomain hI, Submodule.mem_bot] at hz
  exact he (hz.trans (map_zero e).symm)

end WP.AlgebraicGeometry.MarkedCurves
