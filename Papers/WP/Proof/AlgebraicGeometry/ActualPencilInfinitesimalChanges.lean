import Papers.WP.Proof.AlgebraicGeometry.ActualMonogenicDerivativeTrace
import Mathlib.Tactic.Ring

/-! Normalized commutative first-order changes of a multiplication table. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Polynomial Module

namespace WP.AlgebraicGeometry.MarkedCurves.PencilTangent

variable {R B : Type} [CommRing R] [CommRing B] [Algebra R B]

/-- Infinitesimal changes of basis fixing the unit vector. -/
def changes (R B : Type) [CommRing R] [CommRing B] [Algebra R B] :
    Submodule R (Module.End R B) where
  carrier := {f | f 1 = 0}
  zero_mem' := rfl
  add_mem' := by
    intro f g hf hg
    exact (congrArg₂ (· + ·) hf hg).trans (add_zero _)
  smul_mem' := by
    intro a f hf
    exact (congrArg (a • ·) hf).trans (smul_zero _)

/-- The three linearized identities for a commutative, associative table
with a specified unit. -/
def cycles (R B : Type) [CommRing R] [CommRing B] [Algebra R B] :
    Submodule R (B →ₗ[R] B →ₗ[R] B) where
  carrier := {c | (∀ a, c 1 a = 0) ∧ (∀ a b, c a b = c b a) ∧
    ∀ a b d, c (a * b) d + c a b * d = c a (b * d) + a * c b d}
  zero_mem' := by simp
  add_mem' := by
    rintro c d ⟨hc, hs, ha⟩ ⟨hd, ht, hb⟩
    simp only [Set.mem_ofPred_eq, LinearMap.add_apply]
    refine ⟨fun a => by rw [hc, hd, add_zero], fun a b => by rw [hs a b, ht a b], ?_⟩
    intro a b e
    rw [add_mul, mul_add, add_add_add_comm, ha, hb, add_add_add_comm]
  smul_mem' := by
    rintro r c ⟨hc, hs, ha⟩
    simp only [Set.mem_ofPred_eq, LinearMap.smul_apply]
    refine ⟨fun a => by rw [hc, smul_zero], fun a b => by rw [hs a b], ?_⟩
    intro a b d
    rw [smul_mul_assoc, mul_smul_comm, ← smul_add, ← smul_add, ha]

def coboundary (f : Module.End R B) : B →ₗ[R] B →ₗ[R] B :=
  LinearMap.mk₂ R (fun a b => a * f b + f a * b - f (a * b))
    (by intros; simp only [add_mul, map_add]; abel)
    (by intros; simp only [smul_mul_assoc, map_smul, smul_add, smul_sub])
    (by intros; simp only [mul_add, map_add]; abel)
    (by intros; simp only [mul_smul_comm, map_smul, smul_add, smul_sub])

theorem coboundary_apply (f : Module.End R B) (a b : B) :
    coboundary f a b = a * f b + f a * b - f (a * b) := rfl

theorem coboundary_mem (f : Module.End R B) (h : f 1 = 0) : coboundary f ∈ cycles R B := by
  refine ⟨?_, ?_, ?_⟩
  · intro a
    simp [coboundary_apply, h]
  · intro a b
    rw [coboundary_apply, coboundary_apply, mul_comm a b]
    ring
  · intro a b d
    simp only [coboundary_apply, mul_assoc]
    ring

def delta (R B : Type) [CommRing R] [CommRing B] [Algebra R B] :
    changes R B →ₗ[R] cycles R B where
  toFun f := ⟨coboundary f.val, coboundary_mem f.val f.property⟩
  map_add' := by
    intro f g
    apply Subtype.ext
    ext a b
    simp only [Submodule.coe_add, LinearMap.add_apply, coboundary_apply, add_mul, mul_add]
    abel
  map_smul' := by
    intro r f
    apply Subtype.ext
    ext a b
    simp only [Submodule.coe_smul_of_tower, RingHom.id_apply, LinearMap.smul_apply,
      coboundary_apply, smul_add, smul_sub, smul_mul_assoc, mul_smul_comm]

abbrev Deformations (R B : Type) [CommRing R] [CommRing B] [Algebra R B] :=
  cycles R B ⧸ (delta R B).range

end WP.AlgebraicGeometry.MarkedCurves.PencilTangent
