import Papers.WP.Proof.AlgebraicGeometry.ActualPencilTraceReduction

/-! Reduction of the trace pairing and of infinitesimal multiplication tables. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Polynomial Module

namespace WP.AlgebraicGeometry.MarkedCurves.PencilTangent

variable {R B : Type} [CommRing R] [CommRing B] [Algebra R B]

variable {S A : Type} [CommRing S] [CommRing A] [Algebra R S] [Algebra R A]
    [Algebra S A] [IsScalarTower R S A] {d : R}

namespace Reduction

variable (Q : Reduction R B S A d)
local notation "r" => algebraMap R S

variable (h : Denominator R B d)

theorem operators_vector (f : changes R B) :
    Q.operators f.val ∈ vectors S A ↔ f ∈ h.numerator.range := by
  rw [h.numerator_range]
  constructor
  · intro hf x y
    apply (Q.fibre _).mp
    have he := hf (Q.proj x) (Q.proj y)
    rw [← map_mul, Q.operators_apply, Q.operators_apply, Q.operators_apply] at he
    rw [coboundary_apply, map_sub, map_add, map_mul, map_mul, he, sub_self]
  intro hf a b
  obtain ⟨x, rfl⟩ := Q.onto a
  obtain ⟨y, rfl⟩ := Q.onto b
  have he := (Q.fibre _).mpr (hf x y)
  rw [coboundary_apply, map_sub, map_add, map_mul, map_mul, sub_eq_zero] at he
  rw [← map_mul, Q.operators_apply, Q.operators_apply, Q.operators_apply, he]

def variation : cycles R B →ₗ[R] vectors S A :=
  (Q.operators.comp ((changes R B).subtype.comp h.numerator)).codRestrict
    ((vectors S A).restrictScalars R)
    (fun c => (Q.operators_vector h _).mpr ⟨c, rfl⟩)

theorem variation_apply (c : cycles R B) (x : B) :
    (Q.variation h c).val (Q.proj x) = Q.proj ((h.numerator c).val x) :=
  Q.operators_apply _ x

def defect : Dual R B →ₗ[R] TraceDefect S A :=
  ((Algebra.traceForm S A).range.mkQ.restrictScalars R).comp Q.forms

variable [Module.Free R B]

theorem lift_divisible {N : Type} [AddCommGroup N] [Module R N] (f : B →ₗ[R] N)
    (hf : ∀ x, ∃ y, d • y = f x) : ∃ g : B →ₗ[R] N, d • g = f := by
  let b := Module.Free.chooseBasis R B
  choose w hw using fun i => hf (b i)
  refine ⟨b.constr R w, b.ext ?_⟩
  intro i
  rw [LinearMap.smul_apply, b.constr_basis, hw]

theorem defect_surjective : Function.Surjective Q.defect :=
  (Algebra.traceForm S A).range.mkQ_surjective.comp
    (Q.reduce_onto (Algebra.linearMap R S) Q.base)

include h in
theorem defect_ker : LinearMap.ker Q.defect = (Algebra.traceForm R B).range := by
  ext f
  change (Algebra.traceForm S A).range.mkQ (Q.forms f) = 0 ↔ _
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  constructor
  · rintro ⟨a, ha⟩
    obtain ⟨x, rfl⟩ := Q.onto a
    have hh : ∀ y, ∃ z, d • z = (f - Algebra.traceForm R B x) y := by
      intro y
      apply (Q.ker _).mp
      rw [← Q.forms_apply, map_sub, Q.trace_form, ha, sub_self]
      rfl
    obtain ⟨g, hg⟩ := lift_divisible _ hh
    obtain ⟨b, hb⟩ := h.lift g
    exact ⟨b + x, by rw [map_add, hb, hg, sub_add_cancel]⟩
  rintro ⟨x, rfl⟩
  exact ⟨_, (Q.trace_form x).symm⟩

theorem variation_surjective : Function.Surjective (Q.variation h) := by
  intro v
  obtain ⟨g, hg⟩ := Q.reduce_onto Q.proj.toLinearMap Q.onto v.val
  change Q.operators g = v.val at hg
  let f := g - LinearMap.mulLeft R (g 1)
  have hf : f 1 = 0 := by simp [f]
  have he : Q.operators f = v.val := by
    ext a
    obtain ⟨x, rfl⟩ := Q.onto a
    have h₁ : Q.proj (g 1) = 0 := by
      rw [← Q.operators_apply, hg, map_one, vector_one]
    rw [Q.operators_apply, show f x = g x - g 1 * x from rfl, map_sub, map_mul, h₁,
      zero_mul, sub_zero, ← Q.operators_apply, hg]
  obtain ⟨c, hc⟩ := (Q.operators_vector h ⟨f, hf⟩).mp
    (show Q.operators f ∈ vectors S A by rw [he]; exact v.property)
  refine ⟨c, Subtype.ext ?_⟩
  change Q.operators (h.numerator c).val = _
  rw [hc]
  exact he

theorem variation_ker : LinearMap.ker (Q.variation h) = (delta R B).range := by
  ext c
  rw [LinearMap.mem_ker]
  constructor
  · intro hc
    have hh : ∀ x, ∃ y, d • y = (h.numerator c).val x := by
      intro x
      apply (Q.fibre _).mp
      rw [← Q.variation_apply, hc]
      rfl
    obtain ⟨f, hf⟩ := lift_divisible _ hh
    have he : f 1 = 0 := by
      apply h.regular
      change d • f 1 = d • (0 : B)
      rw [smul_zero, ← LinearMap.smul_apply, hf]
      exact (h.numerator c).property
    refine ⟨⟨f, he⟩, h.numerator_injective ?_⟩
    rw [h.numerator_delta]
    exact Subtype.ext hf
  rintro ⟨f, rfl⟩
  apply Subtype.ext
  ext a
  obtain ⟨x, rfl⟩ := Q.onto a
  rw [Q.variation_apply, h.numerator_delta]
  exact (Q.fibre _).mpr ⟨_, rfl⟩

end Reduction

end WP.AlgebraicGeometry.MarkedCurves.PencilTangent
