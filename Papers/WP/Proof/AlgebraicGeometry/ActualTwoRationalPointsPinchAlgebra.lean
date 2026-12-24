import Mathlib.RingTheory.Adjoin.Tower
import Mathlib.RingTheory.Conductor

/-! The affine ring obtained by identifying two distinct rational points
has finite inclusion into the original algebra and conductor supported on the two points. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.AlgebraicGeometry

variable {K B : Type} [Field K] [CommRing B] [Algebra K B]
    (f g : B →ₐ[K] K)

private abbrev R := f.equalizer g

private theorem exists_separator (h : f ≠ g) : ∃ t : B, f t = 0 ∧ g t = 1 := by
  obtain ⟨b, hb⟩ := DFunLike.ne_iff.mp h
  let t := algebraMap K B (g b - f b)⁻¹ * (b - algebraMap K B (f b))
  refine ⟨t, ?_, ?_⟩
  · simp only [t, map_mul, map_sub, AlgHom.commutes, Algebra.algebraMap_self,
      RingHom.id_apply, sub_self, mul_zero]
  · simp only [t, map_mul, map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply]
    exact inv_mul_cancel₀ (sub_ne_zero.mpr hb.symm)

/-- The actual ring of two rational points with equal values has a finite
inclusion into the original coordinate algebra. -/
theorem twoRationalPointsPinch_finite (h : f ≠ g) : Module.Finite (R f g) B := by
  classical
  obtain ⟨t, ht₀, ht₁⟩ := exists_separator f g h
  apply Module.finite_def.mpr
  refine ⟨{1, t}, ?_⟩
  apply top_unique
  intro b _
  let k := g b - f b
  let b₀ : R f g := ⟨b - algebraMap K B k * t, by
    change f (b - algebraMap K B k * t) = g (b - algebraMap K B k * t)
    simp only [map_sub, map_mul, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply,
      ht₀, ht₁, mul_zero, mul_one, sub_zero, k, sub_sub_cancel]⟩
  let c : R f g := algebraMap K (R f g) k
  have hb : b = b₀ • (1 : B) + c • t := by
    change b = (b - algebraMap K B k * t) * 1 + algebraMap K B k * t
    rw [mul_one, sub_add_cancel]
  rw [hb]
  have h₀ : (1 : B) ∈ Submodule.span (R f g) (↑({1, t} : Finset B) : Set B) :=
    Submodule.subset_span (by simp)
  have h₁ : t ∈ Submodule.span (R f g) (↑({1, t} : Finset B) : Set B) :=
    Submodule.subset_span (by simp)
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ h₀) (Submodule.smul_mem _ _ h₁)

/-- The genuine affine pinching algebra is of finite type over the field. -/
theorem twoRationalPointsPinch_finiteType [Algebra.FiniteType K B] (h : f ≠ g) :
    Algebra.FiniteType K (R f g) := by
  refine ⟨fg_of_fg_of_fg K (R f g) B (Algebra.FiniteType.out (R := K) (A := B))
    (Module.finite_def.mp (twoRationalPointsPinch_finite f g h)) Subtype.val_injective⟩

/-- The conductor of the pinching algebra is precisely the intersection of
the two original maximal ideals. -/
theorem twoRationalPointsPinch_conductor (h : f ≠ g) :
    conductor (R f g) (0 : B) = RingHom.ker f.toRingHom ⊓ RingHom.ker g.toRingHom := by
  obtain ⟨t, ht₀, ht₁⟩ := exists_separator f g h
  ext b
  rw [mem_conductor_iff, Algebra.adjoin_singleton_zero, Ideal.mem_inf, RingHom.mem_ker,
    RingHom.mem_ker]
  have hRange (x : B) : x ∈ (⊥ : Subalgebra (R f g) B) ↔ f x = g x := by
    rw [Algebra.mem_bot]
    change (∃ a : R f g, (a : B) = x) ↔ _
    constructor
    · rintro ⟨a, rfl⟩
      exact a.property
    · intro hₓ
      exact ⟨⟨x, hₓ⟩, rfl⟩
  simp only [hRange, map_mul]
  constructor
  · intro hb
    have h₁ := hb 1
    have ht := hb t
    rw [map_one, map_one, mul_one, mul_one] at h₁
    rw [ht₀, ht₁, mul_zero, mul_one] at ht
    exact ⟨h₁.trans ht.symm, ht.symm⟩
  · rintro ⟨h₀, h₁⟩ a
    change f b = 0 at h₀
    change g b = 0 at h₁
    rw [h₀, h₁, zero_mul, zero_mul]

end WP.AlgebraicGeometry
