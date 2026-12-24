import Mathlib.RingTheory.GradedAlgebra.Basic

/-! Ground field constants in the degree-zero piece of the actual coordinate ring. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry

universe u v

variable {K : Type u} {A : Type v} [Field K] [CommRing A] [Algebra K A]
  (𝒜 : ℕ → Submodule K A) [GradedRing 𝒜]

private def constantsToDegreeZero : K →+* (𝒜 0) where
  toFun k := ⟨algebraMap K A k, by
    rw [Algebra.algebraMap_eq_smul_one]
    exact (𝒜 0).smul_mem k (SetLike.one_mem_graded 𝒜)⟩
  map_one' := Subtype.ext (map_one (algebraMap K A))
  map_mul' x y := Subtype.ext (map_mul (algebraMap K A) x y)
  map_zero' := Subtype.ext (map_zero (algebraMap K A))
  map_add' x y := Subtype.ext (map_add (algebraMap K A) x y)

/-- If every element of degree zero is constant, its ring is the ground field. -/
def actualGradedDegreeZero_equivGroundField [Nontrivial A]
    (hConst : ∀ a ∈ 𝒜 0, ∃ k : K, algebraMap K A k = a) : (𝒜 0) ≃+* K := by
  let f := constantsToDegreeZero 𝒜
  have hf : Function.Injective f := by
    intro k l h
    exact (RingHom.injective (algebraMap K A)) (congrArg Subtype.val h)
  have hg : Function.Surjective f := by
    intro a
    obtain ⟨k, hk⟩ := hConst a.1 a.2
    exact ⟨k, Subtype.ext hk⟩
  exact (RingEquiv.ofBijective f ⟨hf, hg⟩).symm

omit [GradedRing 𝒜] in
/-- A degree-zero nonzero constant is a unit in the full coordinate ring. -/
theorem actualGradedDegreeZero_nonzero_isUnit
    (hConst : ∀ a ∈ 𝒜 0, ∃ k : K, algebraMap K A k = a)
    {a : A} (ha : a ∈ 𝒜 0) (hna : a ≠ 0) : IsUnit a := by
  obtain ⟨k, hk⟩ := hConst a ha
  have hk0 : k ≠ 0 := fun h => hna (by simpa only [h, map_zero] using hk.symm)
  rw [← hk]
  exact (isUnit_iff_ne_zero.mpr hk0).map (algebraMap K A)

end WP.AlgebraicGeometry
