import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness

/-! Simultaneous avoidance by a regular homogeneous projective equation. -/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry
open scoped nonZeroDivisors

namespace WP.AlgebraicGeometry

universe u v w

/-- A prescribed-degree system with a section outside each specified projective
prime and each associated prime has one regular section satisfying every avoidance. -/
theorem exists_actualProj_regular_homogeneous_avoidance
    {K : Type u} [Field K] [Infinite K] {A : Type v} [CommRing A] [Algebra K A]
    [IsNoetherianRing A] (𝒜 : ℕ → Submodule K A) [GradedRing 𝒜]
    {I : Type w} [Finite I] (p : I → Proj 𝒜) (d : ℕ)
    (hPoint : ∀ i, ∃ f : 𝒜 d, p i ∈ Proj.basicOpen 𝒜 (f : A))
    (hAssociated : ∀ P ∈ associatedPrimes A A, ∃ f : 𝒜 d, (f : A) ∉ P) :
    ∃ f : 𝒜 d, IsRegular (f : A) ∧ ∀ i, p i ∈ Proj.basicOpen 𝒜 (f : A) := by
  let : Finite (associatedPrimes A A) :=
    Set.finite_coe_iff.mpr (associatedPrimes.finite A A)
  let J : I ⊕ associatedPrimes A A → Ideal A :=
    Sum.elim (fun i => (p i).asHomogeneousIdeal.toIdeal) Subtype.val
  let V (i : I ⊕ associatedPrimes A A) : Submodule K (𝒜 d) :=
    (Submodule.restrictScalars K (J i : Submodule A A)).comap (𝒜 d).subtype
  have hMiss (i : I ⊕ associatedPrimes A A) : ∃ f : 𝒜 d, (f : A) ∉ J i := by
    cases i with
    | inl i =>
      obtain ⟨f, hf⟩ := hPoint i
      exact ⟨f, (Proj.mem_basicOpen 𝒜 (f : A) (p i)).mp hf⟩
    | inr P => exact hAssociated P.1 P.2
  have hProper (i : I ⊕ associatedPrimes A A) : V i ≠ ⊤ := by
    obtain ⟨f, hf⟩ := hMiss i
    intro htop
    apply hf
    change f ∈ V i
    rw [htop]
    exact Submodule.mem_top
  obtain ⟨f, hf⟩ := Submodule.exists_forall_notMem_of_forall_ne_top V hProper
  have hRegular : (f : A) ∈ A⁰ := by
    by_contra hZero
    have hUnion : (f : A) ∈ ⋃ P ∈ associatedPrimes A A, (P : Set A) := by
      rw [biUnion_associatedPrimes_eq_compl_nonZeroDivisors]
      exact hZero
    obtain ⟨P, hP, hfP⟩ := Set.mem_iUnion₂.mp hUnion
    exact (hf (.inr ⟨P, hP⟩)) hfP
  refine ⟨f, isRegular_iff_mem_nonZeroDivisors.mpr hRegular, fun i => ?_⟩
  exact (Proj.mem_basicOpen 𝒜 (f : A) (p i)).mpr (hf (.inl i))

end WP.AlgebraicGeometry
