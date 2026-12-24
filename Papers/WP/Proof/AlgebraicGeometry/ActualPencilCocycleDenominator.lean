import Papers.WP.Proof.AlgebraicGeometry.ActualPencilMonicVectorTrace

/-! The discriminant clears denominators in the infinitesimal change of basis. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Polynomial Module

namespace WP.AlgebraicGeometry.MarkedCurves.PencilTangent

variable {R B : Type} [CommRing R] [CommRing B] [Algebra R B]

/-- A nonzerodivisor on the algebra that annihilates the trace cokernel. -/
structure Denominator (R B : Type) [CommRing R] [CommRing B] [Algebra R B] (d : R) : Prop where
  regular : Function.Injective (fun x : B => d • x)
  injective : Function.Injective (Algebra.traceForm R B)
  lift : ∀ u : Dual R B, ∃ x, Algebra.traceForm R B x = d • u

variable {d : R} (h : Denominator R B d)

namespace Denominator

def liftForm (h : Denominator R B d) : Dual R B →ₗ[R] B where
  toFun u := (h.lift u).choose
  map_add' := by
    intro u v
    apply h.injective
    rw [map_add, (h.lift _).choose_spec, (h.lift _).choose_spec, (h.lift _).choose_spec, smul_add]
  map_smul' := by
    intro r u
    apply h.injective
    rw [RingHom.id_apply, map_smul, (h.lift _).choose_spec, (h.lift _).choose_spec, smul_comm]

include h in
theorem exists_numerator (c : cycles R B) :
    ∃ f : changes R B, delta R B f = d • c := by
  let f := h.liftForm.comp (contract c.val)
  have hf (a : B) : Algebra.traceForm R B (f a) = d • contract c.val a :=
    (h.lift _).choose_spec
  obtain ⟨h₁, hc⟩ := solve h.injective c f d hf
  exact ⟨⟨f, h₁⟩, Subtype.ext hc⟩

def numerator (h : Denominator R B d) : cycles R B →ₗ[R] changes R B where
  toFun c := (h.exists_numerator c).choose
  map_add' := by
    intro c c'
    apply delta_injective h.injective
    rw [map_add, (h.exists_numerator _).choose_spec, (h.exists_numerator _).choose_spec,
      (h.exists_numerator _).choose_spec, smul_add]
  map_smul' := by
    intro r c
    apply delta_injective h.injective
    rw [RingHom.id_apply, map_smul, (h.exists_numerator _).choose_spec,
      (h.exists_numerator _).choose_spec, smul_comm]

theorem delta_numerator (c : cycles R B) : delta R B (h.numerator c) = d • c :=
  (h.exists_numerator c).choose_spec

theorem numerator_delta (f : changes R B) : h.numerator (delta R B f) = d • f := by
  apply delta_injective h.injective
  rw [delta_numerator, map_smul]

theorem numerator_apply (c : cycles R B) (x y : B) :
    coboundary (h.numerator c).val x y = d • c.val x y :=
  DFunLike.congr_fun (DFunLike.congr_fun (congrArg Subtype.val (h.delta_numerator c)) x) y

theorem numerator_injective : Function.Injective h.numerator := by
  intro c c' hc
  apply Subtype.ext
  ext a b
  apply h.regular
  change d • c.val a b = d • c'.val a b
  rw [← h.numerator_apply, ← h.numerator_apply, hc]

include h in
theorem divide (c : cycles R B)
    (hd : ∀ x y, ∃ z, d • z = c.val x y) :
    ∃ u : cycles R B, d • u = c := by
  choose f hf using hd
  let g : B →ₗ[R] B →ₗ[R] B :=
    LinearMap.mk₂ R f
      (by
        intro x y z
        apply h.regular
        simp only [hf, smul_add, map_add, LinearMap.add_apply])
      (by
        intro r x y
        apply h.regular
        change d • f _ _ = d • r • f _ _
        rw [hf, map_smul, LinearMap.smul_apply, smul_comm d r, hf])
      (by
        intro x y z
        apply h.regular
        simp only [hf, smul_add, map_add])
      (by
        intro r x y
        apply h.regular
        change d • f _ _ = d • r • f _ _
        rw [hf, map_smul, smul_comm d r, hf])
  have hg (x y : B) : d • g x y = c.val x y := hf x y
  have hc : g ∈ cycles R B := by
    refine ⟨?_, ?_, ?_⟩
    · intro a
      apply h.regular
      simp only [hg, c.property.1, smul_zero]
    · intro a b
      apply h.regular
      simp only [hg]
      exact c.property.2.1 _ _
    intro a b e
    apply h.regular
    simp only [smul_add, ← smul_mul_assoc, hg]
    rw [smul_mul_assoc, ← mul_smul_comm, hg]
    exact c.property.2.2 _ _ _
  refine ⟨⟨g, hc⟩, Subtype.ext ?_⟩
  ext x y
  exact hg _ _

theorem numerator_range (f : changes R B) :
    f ∈ h.numerator.range ↔ ∀ x y, ∃ z, d • z = coboundary f.val x y := by
  constructor
  · rintro ⟨c, rfl⟩ x y
    exact ⟨_, (h.numerator_apply c x y).symm⟩
  intro hv
  obtain ⟨c, hc⟩ := h.divide (delta R B f) hv
  exact ⟨c, delta_injective h.injective ((h.delta_numerator c).trans hc)⟩

end Denominator

end WP.AlgebraicGeometry.MarkedCurves.PencilTangent
