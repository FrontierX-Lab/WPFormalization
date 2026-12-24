import Papers.WP.Proof.AlgebraicGeometry.ActualPencilCocycleTraceContraction

/-! The infinitesimal automorphisms of a monogenic algebra equal the kernel of its trace pairing. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Polynomial Module

namespace WP.AlgebraicGeometry.MarkedCurves.PencilTangent

variable {R B : Type} [CommRing R] [CommRing B] [Algebra R B]

/-- Derivations of the table algebra relative to its coefficient ring. -/
def vectors (R B : Type) [CommRing R] [CommRing B] [Algebra R B] :
    Submodule R (Module.End R B) where
  carrier := {f | ∀ a b, f (a * b) = a * f b + f a * b}
  zero_mem' := by simp
  add_mem' := by
    intro f g hf hg a b
    rw [LinearMap.add_apply, hf a b, hg a b, LinearMap.add_apply, LinearMap.add_apply,
      mul_add, add_mul, add_add_add_comm]
  smul_mem' := by
    intro c f hf a b
    rw [LinearMap.smul_apply, hf a b, LinearMap.smul_apply, LinearMap.smul_apply,
      smul_add, mul_smul_comm, smul_mul_assoc]

theorem vector_one (f : vectors R B) : f.val 1 = 0 := by
  have h := f.property 1 1
  simp only [one_mul, mul_one] at h
  exact add_right_cancel (h.symm.trans (zero_add _).symm)

namespace Monic

variable {p : R[X]} (hp : p.Monic)
local notation "A" => AdjoinRoot p
local notation "π" => AdjoinRoot.mkₐ p
local notation "σ" => AdjoinRoot.modByMonicHom hp

variable (e : AdjoinRoot p ≃ₐ[R] B)

def project : R[X] →ₐ[R] B := e.toAlgHom.comp (AdjoinRoot.mkₐ p)

def sectionMap : B →ₗ[R] R[X] := (AdjoinRoot.modByMonicHom hp).comp e.symm.toLinearEquiv.toLinearMap

theorem section_project (u : R[X]) :
    sectionMap hp e (project e u) + p * (u /ₘ p) = u := by
  change σ (e.symm (e (π u))) + _ = _
  rw [AlgEquiv.symm_apply_apply, rep_add]

theorem project_section (a : B) : project e (sectionMap hp e a) = a := by
  change e (π (σ (e.symm a))) = _
  rw [eval_rep, AlgEquiv.apply_symm_apply]

theorem project_zero : project e p = 0 := by
  change e (π p) = 0
  rw [eq_zero, map_zero]

variable [Nontrivial R]

include hp in
theorem trace_kernel (a : B) :
    Algebra.traceForm R B a = 0 ↔ project e (derivative p) * a = 0 := by
  have h : Algebra.traceForm R B a = 0 ↔ Algebra.traceForm R A (e.symm a) = 0 := by
    rw [LinearMap.ext_iff, LinearMap.ext_iff]
    constructor
    · intro h x
      have he := h (e x)
      rw [Algebra.traceForm_apply, ← Algebra.trace_eq_of_algEquiv e, map_mul,
        AlgEquiv.apply_symm_apply]
      exact he
    intro h x
    have he := h (e.symm x)
    rw [Algebra.traceForm_apply, ← map_mul, Algebra.trace_eq_of_algEquiv] at he
    exact he
  rw [h, ← trace_formula hp, LinearMap.comp_apply, LinearMap.mulLeft_apply,
    LinearEquiv.coe_coe, map_eq_zero_iff _ (LinearEquiv.injective _),
    ← e.injective.eq_iff, map_mul e, AlgEquiv.apply_symm_apply, map_zero]
  rfl

omit [Nontrivial R] in
theorem vector_eval (v : vectors R B) (u : R[X]) :
    v.val (project e u) = project e (derivative u) * v.val (project e X) :=
  derivation_on_polynomial (project e) (v.val.comp (project e).toLinearMap)
    (fun f g => by
      change v.val (project e (f * g)) = _
      rw [map_mul, v.property]
      rfl) u

def evalMap : vectors R B →ₗ[R] B :=
  (LinearMap.applyₗ (project e X)).comp (vectors R B).subtype

omit [Nontrivial R] in
theorem evalMap_injective : Function.Injective (evalMap e) := by
  intro v w h
  change v.val (project e X) = w.val (project e X) at h
  apply Subtype.ext
  ext x
  obtain ⟨a, rfl⟩ := e.surjective x
  obtain ⟨f, rfl⟩ := AdjoinRoot.mk_surjective a
  change v.val (project e f) = w.val (project e f)
  rw [vector_eval e v f, vector_eval e w f, h]

include hp in
theorem evalMap_range : (evalMap e).range = LinearMap.ker (Algebra.traceForm R B) := by
  ext a
  rw [LinearMap.mem_ker, trace_kernel hp e]
  constructor
  · rintro ⟨v, rfl⟩
    change project e (derivative p) * v.val (project e X) = 0
    rw [← vector_eval, project_zero, map_zero]
  intro ha
  let D := (LinearMap.mulRight R a).comp ((project e).toLinearMap.comp derivative)
  let v := D.comp (sectionMap hp e)
  have Dmul (f g : R[X]) : D (f * g) = project e f * D g + D f * project e g := by
    change project e (derivative (f * g)) * a =
      project e f * (project e (derivative g) * a) + project e (derivative f) * a * project e g
    rw [derivative_mul, map_add, map_mul, map_mul]
    ring
  have hv (f : R[X]) : v (project e f) = D f := by
    have h := congrArg D (section_project hp e f)
    rw [map_add, Dmul p, project_zero, show D p = 0 from ha, zero_mul, zero_mul,
      add_zero, add_zero] at h
    exact h
  have hm : v ∈ vectors R B := by
    intro x y
    obtain ⟨f, rfl⟩ : ∃ f, project e f = x := ⟨_, project_section hp e x⟩
    obtain ⟨g, rfl⟩ : ∃ g, project e g = y := ⟨_, project_section hp e y⟩
    rw [← map_mul, hv, hv, hv, Dmul]
  refine ⟨⟨v, hm⟩, ?_⟩
  change v (project e X) = _
  rw [hv]
  change project e (derivative X) * a = a
  rw [derivative_X, map_one, one_mul]

def vectorKernel :
    vectors R B ≃ₗ[R] LinearMap.ker (Algebra.traceForm R B) :=
  (LinearEquiv.ofInjective (evalMap e) (evalMap_injective e)).trans
    (LinearEquiv.ofEq _ _ (evalMap_range hp e))

end Monic

end WP.AlgebraicGeometry.MarkedCurves.PencilTangent
