import Mathlib.RingTheory.Flat.Equalizer
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.RingTheory.Noetherian.Basic

/-! A principal fibre equation lifts to the actual local defining ideal of a flat family. -/

noncomputable section
set_option autoImplicit false

open TensorProduct

namespace WP.AlgebraicGeometry

variable {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
variable [Algebra R A] [Algebra R B]

/-- The fibre ideal of a defining ideal in a flat quotient is its actual base change. -/
theorem relativeNodeDefiningIdeal_inf_map_eq_mul (φ : A →ₐ[R] B) (surj : Function.Surjective φ)
    [Module.Flat R B] (m : Ideal R) :
    RingHom.ker φ.toRingHom ⊓ m.map (algebraMap R A) =
      m.map (algebraMap R A) * RingHom.ker φ.toRingHom := by
  let I := RingHom.ker φ.toRingHom
  let J := I.restrictScalars R
  let κ := R ⧸ m
  change I ⊓ m.map (algebraMap R A) = m.map (algebraMap R A) * I
  apply le_antisymm _ (le_inf Ideal.mul_le_right Ideal.mul_le_left)
  have hEx : Function.Exact J.subtype φ.toLinearMap :=
    LinearMap.exact_subtype_ker_map φ.toLinearMap
  have hinj := LinearMap.lTensor_injective_of_exact_of_flat φ.toLinearMap surj J.subtype
    J.injective_subtype hEx κ
  intro a ha
  have haI : a ∈ I := (Ideal.mem_inf.mp ha).1
  have haM : a ∈ m.map (algebraMap R A) := (Ideal.mem_inf.mp ha).2
  let aa : J := ⟨a, haI⟩
  have hz : (J.subtype.lTensor κ) (1 ⊗ₜ[R] aa) = 0 := by
    rw [LinearMap.lTensor_tmul]
    change (1 : κ) ⊗ₜ[R] a = 0
    have hm : a ∈ LinearMap.ker (TensorProduct.mk R κ A 1) := by
      rw [LinearMap.ker_tensorProductMk, Ideal.smul_top_eq_map]
      exact haM
    exact hm
  have haa : aa ∈ m • (⊤ : Submodule R J) := by
    rw [← LinearMap.ker_tensorProductMk]
    apply hinj
    rw [map_zero]
    exact hz
  have hmapped : a ∈ (m • (⊤ : Submodule R J)).map J.subtype :=
    Submodule.mem_map.mpr ⟨aa, haa, rfl⟩
  rw [Submodule.map_smul'', Submodule.map_top, Submodule.range_subtype,
    ← Ideal.smul_restrictScalars, Ideal.smul_eq_mul] at hmapped
  exact hmapped

/-- A lifted generator of the actual fibre defining ideal generates the original local defining
ideal. -/
theorem relativeNodeDefiningIdeal_span_of_fibre_of_finiteKernel
    (φ : A →ₐ[R] B) (surj : Function.Surjective φ)
    (hFG : (RingHom.ker φ.toRingHom).FG)
    [Module.Flat R B] [IsLocalRing A]
    (m : Ideal R) (hm : m.map (algebraMap R A) ≤ IsLocalRing.maximalIdeal A)
    (g : A) (hg : g ∈ RingHom.ker φ.toRingHom)
    (hFibre : (RingHom.ker φ.toRingHom).map (Ideal.Quotient.mk (m.map (algebraMap R A))) =
      Ideal.span {Ideal.Quotient.mk (m.map (algebraMap R A)) g}) :
    RingHom.ker φ.toRingHom = Ideal.span {g} := by
  let I := RingHom.ker φ.toRingHom
  let M := m.map (algebraMap R A)
  let q := Ideal.Quotient.mk M
  let J : Ideal A := Ideal.span {g}
  have hj : J ≤ I := (Ideal.span_singleton_le_iff_mem _).mpr hg
  have hgeneration : I ≤ J ⊔ M * I := by
    intro a ha
    have hqa : q a ∈ I.map q := Ideal.mem_map_of_mem q ha
    rw [hFibre, Ideal.mem_span_singleton] at hqa
    obtain ⟨b', hb'⟩ := hqa
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b'
    have hrem : a - g * b ∈ I ⊓ M := by
      refine Ideal.mem_inf.mpr ⟨I.sub_mem ha (I.mul_mem_right b hg), ?_⟩
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      change q (a - g * b) = 0
      rw [map_sub, map_mul, hb', sub_self]
    have hrem' : a - g * b ∈ M * I := by
      rw [← relativeNodeDefiningIdeal_inf_map_eq_mul φ surj m]
      exact hrem
    exact Submodule.mem_sup.mpr
      ⟨g * b, J.mul_mem_right b (Ideal.subset_span (Set.mem_singleton g)),
        a - g * b, hrem', by rw [add_comm, sub_add_cancel]⟩
  have hJac : M ≤ (⊥ : Ideal A).jacobson := by
    rw [IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top]
    exact hm
  have hEq := Submodule.sup_eq_sup_smul_of_le_smul_of_le_jacobson
    (N := J) (N' := I) hFG hJac hgeneration
  simpa only [sup_eq_right.mpr hj, Submodule.bot_smul, sup_bot_eq] using hEq

/-- The original defining equation over a Noetherian ambient. -/
theorem relativeNodeDefiningIdeal_span_of_fibre (φ : A →ₐ[R] B) (surj : Function.Surjective φ)
    [Module.Flat R B] [IsLocalRing A] [IsNoetherianRing A]
    (m : Ideal R) (hm : m.map (algebraMap R A) ≤ IsLocalRing.maximalIdeal A)
    (g : A) (hg : g ∈ RingHom.ker φ.toRingHom)
    (hFibre : (RingHom.ker φ.toRingHom).map (Ideal.Quotient.mk (m.map (algebraMap R A))) =
      Ideal.span {Ideal.Quotient.mk (m.map (algebraMap R A)) g}) :
    RingHom.ker φ.toRingHom = Ideal.span {g} :=
  relativeNodeDefiningIdeal_span_of_fibre_of_finiteKernel φ surj (IsNoetherian.noetherian _)
    m hm g hg hFibre

end WP.AlgebraicGeometry
