import Papers.WP.Proof.External.Classical.ActualTranscendentalChartGenerator

/-! Dimension greater than one gives two algebraically independent functions
among the original affine generators. -/

noncomputable section
set_option autoImplicit false

open Polynomial
open scoped TensorProduct

namespace WP.NefFoundations.Hyperplane

variable {K A : Type} [Field K] [CommRing A] [Algebra K A]

variable [IsDomain A]

theorem second_generator {s : Set A} (hs : Algebra.adjoin K s = ⊤)
    {I : Ideal A} (hi : I ≠ ⊥) {x : A}
    (hx : Transcendental K (Ideal.Quotient.mkₐ K I x)) :
    ∃ y ∈ s, Transcendental (Algebra.adjoin K ({x} : Set A)) y := by
  by_contra! h
  obtain ⟨a, ha, hn⟩ := (Submodule.ne_bot_iff I).mp hi
  have hm : a ∈ Algebra.adjoin K s := by rw [hs]; trivial
  have hal : IsAlgebraic (Algebra.adjoin K ({x} : Set A)) a :=
    IsAlgebraic.adjoin_of_forall_isAlgebraic
      (fun y hy => not_not.mp (h y hy.1))
      (isAlgebraic_algebraMap (⟨a, hm⟩ : Algebra.adjoin K s))
  obtain ⟨q, hq, hz⟩ := hal.exists_nonzero_coeff_and_aeval_eq_zero
    (mem_nonZeroDivisors_iff_ne_zero.mpr hn)
  apply hq
  apply injective_mod_prime_on_coordinate hx
  rw [← Polynomial.X_mul_divX_add q, map_add, map_mul, aeval_X, aeval_C] at hz
  exact (I.add_mem_iff_right (I.mul_mem_right _ ha)).mp (hz.symm ▸ I.zero_mem)

theorem independent_generators {s : Set A} (hs : Algebra.adjoin K s = ⊤)
    (hd : 1 < ringKrullDim A) :
    ∃ p : Bool → A, (∀ i, p i ∈ s) ∧ AlgebraicIndependent K p := by
  have h : ¬ Ring.KrullDimLE 1 A := by
    rw [Ring.krullDimLE_iff, Nat.cast_one]
    exact not_le.mpr hd
  rw [Ring.krullDimLE_one_iff_of_noZeroDivisors] at h
  push Not at h
  obtain ⟨I, hi, hp, hm⟩ := h
  obtain ⟨x, hxs, hx⟩ := generator_mod_prime hs I hm
  obtain ⟨y, hys, hy⟩ := second_generator hs hi hx
  have ht : Transcendental K x := fun h => hx (h.algHom _)
  let u : Unit → A := fun _ => x
  have hu : AlgebraicIndependent K u := algebraicIndependent_unique_type_iff.mpr ht
  have hv : AlgebraicIndependent K (fun o : Option Unit => o.elim y u) := by
    apply AlgebraicIndependent.option_iff.mpr
    refine ⟨hu, ?_⟩
    rw [show Set.range u = {x} from Set.range_const]
    exact hy
  let f : Bool → Option Unit := fun b => if b then some () else none
  have hf : Function.Injective f := by
    intro i j
    cases i <;> cases j <;> simp [f]
  refine ⟨_, ?_, hv.comp f hf⟩
  intro i
  cases i
  · exact hys
  · exact hxs

end WP.NefFoundations.Hyperplane
