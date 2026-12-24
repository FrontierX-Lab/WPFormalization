import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.LinearAlgebra.Quotient.Basic

/-! A pair of scalar targets lifts once both coordinates lift together
after clearing a denominator at each maximal ideal. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry

variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    (f : M →ₗ[R] R × R)

/-- The original scalar pair map is surjective when each pair has a common
local numerator at every original maximal localization. -/
theorem actualAffinePair_surjective_of_localized_numerators
    (h : ∀ (P : Ideal R) [P.IsMaximal] (y : R × R), ∃ d : P.primeCompl, ∃ x : M,
      algebraMap R (Localization.AtPrime P) (f x).1 =
        algebraMap R (Localization.AtPrime P) ((d : R) * y.1) ∧
      algebraMap R (Localization.AtPrime P) (f x).2 =
        algebraMap R (Localization.AtPrime P) ((d : R) * y.2)) :
    Function.Surjective f := by
  intro y
  let l : R →ₗ[R] R × R := (LinearMap.id : R →ₗ[R] R).smulRight y
  let I : Ideal R := (LinearMap.range f).comap l
  have goal : (1 : R) ∈ I := by
    by_contra hn
    have hne : I ≠ ⊤ := fun hh => hn (hh.symm ▸ Submodule.mem_top)
    obtain ⟨P,hP,hIP⟩ := I.exists_le_maximal hne
    let : P.IsMaximal := hP
    obtain ⟨d,x,h₀,h₁⟩ := h P y
    obtain ⟨e₀,he₀⟩ := (IsLocalization.eq_iff_exists P.primeCompl (Localization.AtPrime P)).mp h₀
    obtain ⟨e₁,he₁⟩ := (IsLocalization.eq_iff_exists P.primeCompl (Localization.AtPrime P)).mp h₁
    let e := e₀ * e₁
    have he : (e : R) • f x = (e : R) • ((d : R) • y) := by
      apply Prod.ext
      · change ((e₀ : R) * e₁) * (f x).1 = ((e₀ : R) * e₁) * ((d : R) * y.1)
        rw [mul_comm (e₀ : R), mul_assoc, he₀, ← mul_assoc, mul_comm (e₁ : R)]
      · change ((e₀ : R) * e₁) * (f x).2 = ((e₀ : R) * e₁) * ((d : R) * y.2)
        rw [mul_assoc, he₁, ← mul_assoc]
    have hId : ((e * d : P.primeCompl) : R) ∈ I := by
      change l ((e * d : P.primeCompl) : R) ∈ LinearMap.range f
      refine ⟨(e : R) • x, ?_⟩
      change f ((e : R) • x) = ((e : R) * (d : R)) • y
      rw [map_smul, he, mul_smul]
    exact (e * d).prop (hIP hId)
  change l 1 ∈ LinearMap.range f at goal
  simpa [l] using goal

/-- A given original scalar pair lifts if it has a common local
numerator at every original maximal localization. -/
theorem actualAffinePair_mem_range_of_localized_numerators (y : R × R)
    (h : ∀ (P : Ideal R) [P.IsMaximal], ∃ d : P.primeCompl, ∃ x : M,
      algebraMap R (Localization.AtPrime P) (f x).1 =
        algebraMap R (Localization.AtPrime P) ((d : R) * y.1) ∧
      algebraMap R (Localization.AtPrime P) (f x).2 =
        algebraMap R (Localization.AtPrime P) ((d : R) * y.2)) :
    y ∈ LinearMap.range f := by
  let l : R →ₗ[R] R × R := (LinearMap.id : R →ₗ[R] R).smulRight y
  let I : Ideal R := (LinearMap.range f).comap l
  have goal : (1 : R) ∈ I := by
    by_contra hn
    have hne : I ≠ ⊤ := fun hh => hn (hh.symm ▸ Submodule.mem_top)
    obtain ⟨P,hP,hIP⟩ := I.exists_le_maximal hne
    let : P.IsMaximal := hP
    obtain ⟨d,x,h₀,h₁⟩ := h P
    obtain ⟨e₀,he₀⟩ := (IsLocalization.eq_iff_exists P.primeCompl (Localization.AtPrime P)).mp h₀
    obtain ⟨e₁,he₁⟩ := (IsLocalization.eq_iff_exists P.primeCompl (Localization.AtPrime P)).mp h₁
    let e := e₀ * e₁
    have he : (e : R) • f x = (e : R) • ((d : R) • y) := by
      apply Prod.ext
      · change ((e₀ : R) * e₁) * (f x).1 = ((e₀ : R) * e₁) * ((d : R) * y.1)
        rw [mul_comm (e₀ : R), mul_assoc, he₀, ← mul_assoc, mul_comm (e₁ : R)]
      · change ((e₀ : R) * e₁) * (f x).2 = ((e₀ : R) * e₁) * ((d : R) * y.2)
        rw [mul_assoc, he₁, ← mul_assoc]
    have hId : ((e * d : P.primeCompl) : R) ∈ I := by
      change l ((e * d : P.primeCompl) : R) ∈ LinearMap.range f
      refine ⟨(e : R) • x, ?_⟩
      change f ((e : R) • x) = ((e : R) * (d : R)) • y
      rw [map_smul, he, mul_smul]
    exact (e * d).prop (hIP hId)
  change l 1 ∈ LinearMap.range f at goal
  simpa [l] using goal

end WP.AlgebraicGeometry
