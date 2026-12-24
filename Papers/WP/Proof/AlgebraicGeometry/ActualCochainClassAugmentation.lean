import Mathlib.Algebra.Homology.HomologicalComplex
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.RingTheory.Flat.Basic
import Mathlib.LinearAlgebra.TensorProduct.Prod

/-! A specified original one-cocycle adds a coefficient direction
to degree zero of Čech cochains. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory TensorProduct
open scoped TensorProduct

namespace WP.AlgebraicGeometry

variable {R : Type} [CommRing R] (C : CochainComplex (ModuleCat R) ℕ)

private abbrev d (n : ℕ) := (C.d n (n + 1)).hom

private abbrev term : ℕ → ModuleCat R
  | 0 => C.X 0
  | 1 => ModuleCat.of R (C.X 1 × R)
  | n + 2 => C.X (n + 2)

private abbrev extend (c : C.X 2) : ∀ n, term C n ⟶ term C (n + 1)
  | 0 => ModuleCat.ofHom ((d C 0).prod (0 : C.X 0 →ₗ[R] R))
  | 1 => ModuleCat.ofHom ((d C 1).coprod ((LinearMap.id : R →ₗ[R] R).smulRight c))
  | n + 2 => C.d (n + 2) (n + 3)

/-- Starting with the original augmented complex, retain its constants and add
the given cocycle as one new direction in the differential to the one-cochains. -/
def actualCochainClassAugmentation (c : C.X 2) (hc : d C 2 c = 0) :
    CochainComplex (ModuleCat R) ℕ :=
  CochainComplex.of (term C) (extend C c) (by
    intro n
    rcases n with _ | _ | n
    · apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      change d C 1 (d C 0 x) + (0 : R) • c = 0
      rw [zero_smul, add_zero]
      exact ConcreteCategory.congr_hom (C.d_comp_d 0 1 2) x
    · apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      change d C 2 (d C 1 x.1 + x.2 • c) = 0
      rw [map_add, map_smul, hc, smul_zero, add_zero]
      exact ConcreteCategory.congr_hom (C.d_comp_d 1 2 3) x.1
    · exact C.d_comp_d (n + 2) (n + 3) (n + 4))

private abbrev D (c : C.X 2) (hc : d C 2 c = 0) := actualCochainClassAugmentation C c hc

private theorem augmentation_d (c : C.X 2) (hc : d C 2 c = 0) (n : ℕ) :
    (D C c hc).d n (n + 1) = extend C c n :=
  CochainComplex.of_d (term C) (extend C c) n

theorem actualCochainClassAugmentation_d_zero (c : C.X 2) (hc : d C 2 c = 0) (x : C.X 0) :
    (D C c hc).d 0 1 x = (d C 0 x, 0) := by
  rw [augmentation_d]
  rfl

theorem actualCochainClassAugmentation_d_one (c : C.X 2) (hc : d C 2 c = 0) (x : C.X 1 × R) :
    (D C c hc).d 1 2 x = d C 1 x.1 + x.2 • c := by
  rw [augmentation_d]
  rfl

theorem actualCochainClassAugmentation_d_succ_succ (c : C.X 2) (hc : d C 2 c = 0)
    (n : ℕ) (x : C.X (n + 2)) :
    (D C c hc).d (n + 2) (n + 3) x = d C (n + 2) x := by
  rw [augmentation_d]
  rfl

private theorem flat_prod_ground {M : Type*} [AddCommGroup M] [Module R M] [Module.Flat R M] :
    Module.Flat R (M × R) := by
  apply Module.Flat.iff_rTensor_preserves_injective_linearMap.mpr
  intro A B _ _ _ _ f hf
  let eA := TensorProduct.prodRight R R A M R
  let eB := TensorProduct.prodRight R R B M R
  have h (x : A ⊗[R] (M × R)) :
      eB (f.rTensor (M × R) x) = (f.rTensor M (eA x).1, f.rTensor R (eA x).2) := by
    induction x using TensorProduct.inductionOn with
    | tmul a m => rfl
    | add a b ha hb =>
      simp only [map_add, ha, hb, Prod.fst_add, Prod.snd_add]
      rfl
  intro x y hxy
  apply eA.injective
  have hpair := congrArg eB hxy
  rw [h, h] at hpair
  have hM := Module.Flat.rTensor_preserves_injective_linearMap (M := M) f hf
  have hR := Module.Flat.rTensor_preserves_injective_linearMap (M := R) f hf
  exact Prod.ext (hM (congrArg Prod.fst hpair)) (hR (congrArg Prod.snd hpair))

/-- The augmentation preserves termwise flatness of the original complex. -/
theorem actualCochainClassAugmentation_flat (c : C.X 2) (hc : d C 2 c = 0)
    (hFlat : ∀ n, Module.Flat R (C.X n)) (n : ℕ) : Module.Flat R ((D C c hc).X n) := by
  rcases n with _ | _ | n
  · exact hFlat 0
  · let : Module.Flat R (C.X 1) := hFlat 1
    exact flat_prod_ground (R := R) (M := C.X 1)
  · exact hFlat (n + 2)

/-- Exactness on an original fibre follows when the supplied class gives exactly one
new direction modulo its original coboundaries. All higher maps are inherited. -/
theorem actualCochainClassAugmentation_exact_of_generated
    {K : Type} [Field K] (E : CochainComplex (ModuleCat K) ℕ) (c : E.X 2) (hc : d E 2 c = 0)
    (hi : Function.Injective (d E 0)) (h₀ : Function.Exact (d E 0) (d E 1))
    (hn : c ∉ LinearMap.range (d E 1))
    (hg : ∀ b : E.X 2, d E 2 b = 0 → ∃ a : E.X 1, ∃ r : K, d E 1 a + r • c = b)
    (hAbove : ∀ n, Function.Exact (d E (n + 2)) (d E (n + 3))) :
    Function.Injective (d (D E c hc) 0) ∧
      ∀ n, Function.Exact (d (D E c hc) n) (d (D E c hc) (n + 1)) := by
  constructor
  · intro x y hxy
    change (D E c hc).d 0 1 x = (D E c hc).d 0 1 y at hxy
    rw [actualCochainClassAugmentation_d_zero, actualCochainClassAugmentation_d_zero] at hxy
    exact hi (congrArg Prod.fst hxy)
  · intro n
    rcases n with _ | _ | n
    · intro x
      change (D E c hc).d 1 2 x = 0 ↔ x ∈ Set.range ((D E c hc).d 0 1).hom
      rw [actualCochainClassAugmentation_d_one]
      constructor
      · intro h
        have hx₂ : x.2 = 0 := by
          by_contra hne
          apply hn
          refine ⟨-(x.2⁻¹ • x.1), ?_⟩
          have hr : d E 1 x.1 = -(x.2 • c) := eq_neg_of_add_eq_zero_left h
          rw [map_neg, map_smul, hr, smul_neg, neg_neg, smul_smul, inv_mul_cancel₀ hne, one_smul]
        have hx₁ : d E 1 x.1 = 0 := by simpa only [hx₂, zero_smul, add_zero] using h
        obtain ⟨r, hr⟩ := (h₀ x.1).mp hx₁
        refine ⟨r, ?_⟩
        change (D E c hc).d 0 1 r = x
        rw [actualCochainClassAugmentation_d_zero]
        exact Prod.ext hr hx₂.symm
      · rintro ⟨r, rfl⟩
        change d E 1 ((D E c hc).d 0 1 r).1 + ((D E c hc).d 0 1 r).2 • c = 0
        rw [actualCochainClassAugmentation_d_zero, zero_smul, add_zero]
        exact (h₀ _).mpr ⟨r, rfl⟩
    · intro x
      change (D E c hc).d 2 3 x = 0 ↔ x ∈ Set.range ((D E c hc).d 1 2).hom
      rw [actualCochainClassAugmentation_d_succ_succ E c hc 0]
      constructor
      · intro hx
        obtain ⟨a, r, h⟩ := hg x hx
        refine ⟨(a, r), ?_⟩
        change (D E c hc).d 1 2 (a, r) = x
        rw [actualCochainClassAugmentation_d_one]
        exact h
      · rintro ⟨x, rfl⟩
        change d E 2 ((D E c hc).d 1 2 x) = 0
        rw [actualCochainClassAugmentation_d_one, map_add, map_smul, hc, smul_zero, add_zero]
        exact ConcreteCategory.congr_hom (E.d_comp_d 1 2 3) x.1
    · intro x
      constructor
      · intro hx
        change (D E c hc).d (n + 3) (n + 4) x = 0 at hx
        rw [actualCochainClassAugmentation_d_succ_succ E c hc (n + 1)] at hx
        obtain ⟨y, hy⟩ := (hAbove n x).mp hx
        refine ⟨y, ?_⟩
        change (D E c hc).d (n + 2) (n + 3) y = x
        rw [actualCochainClassAugmentation_d_succ_succ]
        exact hy
      · rintro ⟨y, rfl⟩
        change (D E c hc).d (n + 3) (n + 4) ((D E c hc).d (n + 2) (n + 3) y) = 0
        rw [actualCochainClassAugmentation_d_succ_succ E c hc n,
          actualCochainClassAugmentation_d_succ_succ E c hc (n + 1)]
        exact (hAbove n _).mpr ⟨y, rfl⟩

end WP.AlgebraicGeometry
