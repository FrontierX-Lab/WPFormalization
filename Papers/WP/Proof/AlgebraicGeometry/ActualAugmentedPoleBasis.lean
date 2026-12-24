import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Quotient.Basic

/-! Pole directions spanning the original quotient of cycles by coboundaries. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry

variable {K M Z V : Type} [Field K] [AddCommGroup M] [AddCommGroup Z] [AddCommGroup V]
  [Module K M] [Module K Z] [Module K V]

/-- Normalizing the constant term detects linear independence modulo coboundaries.
Here `Z` is the cycle module, `d` is the differential into it, and `c` assigns the
selected principal parts their overlap cocycles. -/
theorem actualPoleClassMap_injective_of_normalized
    (d : M →ₗ[K] Z) (c : V →ₗ[K] Z) (e : M →ₗ[K] K)
    (hconst : ∀ k : K, ∃ x, d x = 0 ∧ e x = k)
    (h : Function.Injective ((d.prod e).coprod (c.prod (0 : V →ₗ[K] K)))) :
    Function.Injective ((LinearMap.range d).mkQ.comp c) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  have hv' : c v ∈ LinearMap.range d := (Submodule.Quotient.mk_eq_zero _).mp hv
  obtain ⟨x, hx⟩ := hv'
  obtain ⟨a, ha, he⟩ := hconst (e x)
  have hzero : ((d.prod e).coprod (c.prod (0 : V →ₗ[K] K))) (a - x, v) = 0 := by
    apply Prod.ext
    · change d (a - x) + c v = 0
      rw [map_sub, ha, hx, zero_sub, neg_add_cancel]
    · change e (a - x) + 0 = 0
      rw [map_sub, he, sub_self, add_zero]
  exact congrArg Prod.snd (h (hzero.trans (map_zero _).symm))

/-- When the number of independent directions equals the first cohomological dimension,
every original overlap cycle can be corrected by a cochain and those principal parts. -/
theorem exists_actualPoleCorrection_of_normalized
    (d : M →ₗ[K] Z) (c : V →ₗ[K] Z) (e : M →ₗ[K] K)
    [FiniteDimensional K V] [FiniteDimensional K (Z ⧸ LinearMap.range d)]
    (hdim : Module.finrank K V = Module.finrank K (Z ⧸ LinearMap.range d))
    (hconst : ∀ k : K, ∃ x, d x = 0 ∧ e x = k)
    (h : Function.Injective ((d.prod e).coprod (c.prod (0 : V →ₗ[K] K)))) (z : Z) :
    ∃ x v, d x + c v = z := by
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp
    (actualPoleClassMap_injective_of_normalized d c e hconst h)
  obtain ⟨v, hv⟩ := hs ((LinearMap.range d).mkQ z)
  have hdiff : z - c v ∈ LinearMap.range d := (Submodule.Quotient.eq _).mp hv.symm
  obtain ⟨x, hx⟩ := hdiff
  exact ⟨x, v, eq_sub_iff_add_eq.mp hx⟩

/-- The resulting coefficient augmentation is exact from constants through the cycles. -/
theorem actualFinitePoleAugmentation_exact
    (i : K →ₗ[K] M) (d : M →ₗ[K] Z) (c : V →ₗ[K] Z) (e : M →ₗ[K] K)
    [FiniteDimensional K V] [FiniteDimensional K (Z ⧸ LinearMap.range d)]
    (hdim : Module.finrank K V = Module.finrank K (Z ⧸ LinearMap.range d))
    (hi : Function.Exact i d) (he : ∀ k, e (i k) = k)
    (h : Function.Injective ((d.prod e).coprod (c.prod (0 : V →ₗ[K] K)))) :
    Function.Injective (i.prod (0 : K →ₗ[K] V)) ∧
      Function.Exact (i.prod (0 : K →ₗ[K] V)) (d.coprod c) ∧ Function.Surjective (d.coprod c) := by
  have hz (k : K) : d (i k) = 0 := (hi _).mpr ⟨k, rfl⟩
  have hconst (k : K) : ∃ x, d x = 0 ∧ e x = k := ⟨i k, hz k, he k⟩
  refine ⟨?_, ?_, ?_⟩
  · intro a b hab
    have h' : e (i a) = e (i b) := congrArg e (congrArg Prod.fst hab)
    rwa [he, he] at h'
  · rintro ⟨x, v⟩
    constructor
    · intro hx
      change d x + c v = 0 at hx
      have hcv : c v ∈ LinearMap.range d :=
        ⟨-x, by rw [map_neg, eq_neg_of_add_eq_zero_left hx, neg_neg]⟩
      have hv : v = 0 := actualPoleClassMap_injective_of_normalized d c e hconst h
        (((Submodule.Quotient.mk_eq_zero _).mpr hcv).trans (map_zero _).symm)
      rw [hv, map_zero, add_zero] at hx
      obtain ⟨a, ha⟩ := (hi x).mp hx
      exact ⟨a, Prod.ext ha hv.symm⟩
    · rintro ⟨a, ha⟩
      rw [← ha]
      change d (i a) + c 0 = 0
      rw [hz, map_zero, add_zero]
  · intro z
    obtain ⟨x, v, hw⟩ := exists_actualPoleCorrection_of_normalized d c e hdim hconst h z
    exact ⟨(x, v), hw⟩

end WP.AlgebraicGeometry
