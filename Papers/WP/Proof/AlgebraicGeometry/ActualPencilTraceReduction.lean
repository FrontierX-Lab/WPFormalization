import Papers.WP.Proof.AlgebraicGeometry.ActualPencilCocycleDenominator

/-! Operators on a finite algebra and on its reduction modulo one element. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Polynomial Module

namespace WP.AlgebraicGeometry.MarkedCurves.PencilTangent

variable {R B : Type} [CommRing R] [CommRing B] [Algebra R B]

structure Reduction (R B S A : Type) [CommRing R] [CommRing B] [Algebra R B]
    [CommRing S] [CommRing A] [Algebra R S] [Algebra R A] [Algebra S A]
    [IsScalarTower R S A] (d : R) where
  proj : B →ₐ[R] A
  base : Function.Surjective (algebraMap R S)
  ker : ∀ x, algebraMap R S x = 0 ↔ ∃ y, d * y = x
  onto : Function.Surjective proj
  fibre : ∀ x, proj x = 0 ↔ ∃ y, d • y = x
  trace : ∀ x, Algebra.trace S A (proj x) = algebraMap R S (Algebra.trace R B x)

variable {S A : Type} [CommRing S] [CommRing A] [Algebra R S] [Algebra R A]
    [Algebra S A] [IsScalarTower R S A] {d : R}

namespace Reduction

variable (Q : Reduction R B S A d)
local notation "r" => algebraMap R S

section
variable {M N : Type} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [Module S N] [IsScalarTower R S N]

include Q in
theorem scalars : r d = 0 := (Q.ker _).mpr ⟨1, mul_one _⟩

private theorem descend_exists (f : B →ₗ[R] N) :
    ∃ g : A →ₗ[S] N, ∀ x, g (Q.proj x) = f x := by
  have he (x y : B) (h : Q.proj x = Q.proj y) : f x = f y := by
    obtain ⟨z, hz⟩ := (Q.fibre (x - y)).mp (by rw [map_sub, h, sub_self])
    rw [← sub_eq_zero, ← map_sub, ← hz, map_smul, ← algebraMap_smul S d, Q.scalars, zero_smul]
  let g := fun a : A => f (Q.onto a).choose
  have hg (x : B) : g (Q.proj x) = f x := he _ _ (Q.onto _).choose_spec
  let l : A →ₗ[R] N :=
    { toFun := g
      map_add' := by
        intro a b
        obtain ⟨u, rfl⟩ := Q.onto a
        obtain ⟨v, rfl⟩ := Q.onto b
        rw [← map_add, hg, hg, hg, map_add]
      map_smul' := by
        intro t a
        obtain ⟨u, rfl⟩ := Q.onto a
        rw [RingHom.id_apply, ← map_smul, hg, hg, map_smul] }
  exact ⟨LinearMap.extendScalarsOfSurjective Q.base l, hg⟩

def descend : (B →ₗ[R] N) →ₗ[R] A →ₗ[S] N where
  toFun f := (Q.descend_exists f).choose
  map_add' := by
    intro f g
    ext a
    obtain ⟨u, rfl⟩ := Q.onto a
    rw [LinearMap.add_apply, (Q.descend_exists _).choose_spec,
      (Q.descend_exists _).choose_spec, (Q.descend_exists _).choose_spec, LinearMap.add_apply]
  map_smul' := by
    intro t f
    ext a
    obtain ⟨u, rfl⟩ := Q.onto a
    rw [RingHom.id_apply, LinearMap.smul_apply, (Q.descend_exists _).choose_spec,
      (Q.descend_exists _).choose_spec, LinearMap.smul_apply]

theorem descend_apply (f : B →ₗ[R] N) (x : B) :
    Q.descend f (Q.proj x) = f x := (Q.descend_exists f).choose_spec x

def reduce (u : M →ₗ[R] N) : (B →ₗ[R] M) →ₗ[R] A →ₗ[S] N :=
  Q.descend.comp (LinearMap.llcomp R B M N u)

theorem reduce_apply (u : M →ₗ[R] N) (f : B →ₗ[R] M) (x : B) :
    Q.reduce u f (Q.proj x) = u (f x) := Q.descend_apply _ _

theorem reduce_onto [Module.Free R B] (u : M →ₗ[R] N) (hu : Function.Surjective u) :
    Function.Surjective (Q.reduce u) := by
  intro g
  let b := Module.Free.chooseBasis R B
  choose w hw using fun i => hu (g (Q.proj (b i)))
  let f := b.constr R w
  have he : u.comp f = (g.restrictScalars R).comp Q.proj.toLinearMap := by
    apply b.ext
    intro i
    rw [LinearMap.comp_apply, show f (b i) = w i from b.constr_basis _ _ i, hw]
    rfl
  refine ⟨f, ?_⟩
  ext a
  obtain ⟨x, rfl⟩ := Q.onto a
  rw [Q.reduce_apply]
  exact DFunLike.congr_fun he x

end

def forms : Dual R B →ₗ[R] Dual S A :=
  Q.reduce (Algebra.linearMap R S)

def operators : Module.End R B →ₗ[R] Module.End S A :=
  Q.reduce Q.proj.toLinearMap

theorem forms_apply (f : Dual R B) (x : B) : Q.forms f (Q.proj x) = r (f x) :=
  Q.reduce_apply (Algebra.linearMap R S) f x

theorem operators_apply (f : Module.End R B) (x : B) :
    Q.operators f (Q.proj x) = Q.proj (f x) := Q.reduce_apply Q.proj.toLinearMap f x

theorem trace_form (x : B) :
    Q.forms (Algebra.traceForm R B x) = Algebra.traceForm S A (Q.proj x) := by
  ext a
  obtain ⟨y, rfl⟩ := Q.onto a
  rw [Q.forms_apply, Algebra.traceForm_apply, Algebra.traceForm_apply, ← map_mul, Q.trace]

end Reduction

end WP.AlgebraicGeometry.MarkedCurves.PencilTangent
