import Papers.WP.Proof.AlgebraicGeometry.ActualLocalArtinEtaleCompletion
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.DualNumber
import Mathlib.Tactic.Ring

/-! Tangent coordinates selected on the parameter space of marked curves. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Module
open scoped DualNumber

namespace WP.AlgebraicGeometry.MarkedCurves.PencilSlice

variable {K R S B : Type} [Field K] [CommRing R] [CommRing S] [CommRing B]
    (a : R →+* S) (w : S →+* K)

/-- Relative derivations at a given field point, written as ordinary functions. -/
def tangent : Submodule K (S → K) where
  carrier := {D | (∀ x y, D (x + y) = D x + D y) ∧
    (∀ x y, D (x * y) = w x * D y + D x * w y) ∧ ∀ x, D (a x) = 0}
  zero_mem' := by simp
  add_mem' := by
    rintro D E ⟨hd, hd', hd''⟩ ⟨he, he', he''⟩
    simp only [Set.mem_ofPred_eq, Pi.add_apply, hd, he, hd', he', hd'', he'']
    refine ⟨fun _ _ => ?_, fun _ _ => ?_, fun _ => ?_⟩ <;> ring
  smul_mem' := by
    rintro k D ⟨hd, hd', hd''⟩
    simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul, hd, hd', hd'']
    refine ⟨fun _ _ => ?_, fun _ _ => ?_, fun _ => ?_⟩ <;> ring

def evaluate (z : S) : Dual K (tangent a w) :=
  (LinearMap.proj z).comp (tangent a w).subtype

/-- Prescribing the target coordinate values determines exactly one tangent. -/
def Coordinates {ι : Type} (x : ι → S) : Prop :=
  ∀ r : ι → K, ∃! D : tangent a w, ∀ i, D.val (x i) = r i

theorem tangent_finite [Algebra K S] [Algebra.FiniteType K S] (c : K →+* R)
    (hc : a.comp c = algebraMap K S) : Module.Finite K (tangent a w) := by
  classical
  obtain ⟨t, ht⟩ := Algebra.FiniteType.out (R := K) (A := S)
  let f := LinearMap.pi fun i : t => evaluate a w i.val
  apply Module.Finite.of_injective f
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro D h
  apply Subtype.ext
  funext z
  have hz : z ∈ Algebra.adjoin K (t : Set S) := by rw [ht]; trivial
  change D.val z = 0
  induction hz using Algebra.adjoin_induction with
  | mem x hx => exact congrFun h ⟨x, hx⟩
  | algebraMap r => rw [← hc]; exact D.property.2.2 _
  | add x y _ _ hx hy => rw [D.property.1, hx, hy, add_zero]
  | mul x y _ _ hx hy => rw [D.property.2.1, hx, hy, mul_zero, zero_mul, add_zero]

theorem select [Module.Finite K (tangent a w)] {J : Type} (y : J → S)
    (h : ∀ D : tangent a w, (∀ j, D.val (y j) = 0) → D = 0) :
    ∃ (ι : Type) (_ : Fintype ι) (u : ι → J), Coordinates a w (y ∘ u) := by
  classical
  let V := tangent a w
  let l := evaluate a w ∘ y
  have hs : Submodule.span K (Set.range l) = ⊤ := by
    rw [← Submodule.dualAnnihilator_eq_bot_iff, eq_bot_iff]
    intro g hg
    obtain ⟨D, rfl⟩ := (evalEquiv K V).surjective g
    have hz : D = 0 := h D (fun j => (Submodule.mem_dualAnnihilator _).mp hg (l j)
      (Submodule.subset_span (Set.mem_range_self _)))
    rw [hz, map_zero]
    exact Submodule.zero_mem _
  obtain ⟨ι, u, _, ht, hi⟩ := exists_linearIndependent' K l
  let : Finite ι := hi.finite
  let b := Basis.mk hi (ht.trans hs).ge
  have hb (i : ι) : b i = l (u i) := Basis.mk_apply _ _ i
  refine ⟨ι, Fintype.ofFinite ι, u, ?_⟩
  intro r
  obtain ⟨D, hD⟩ := (evalEquiv K V).surjective (b.constr K r)
  refine ⟨D, fun i => ?_, ?_⟩
  · change (evalEquiv K V D) (l (u i)) = r i
    rw [← hb, hD, Basis.constr_basis]
  intro E hE
  apply (evalEquiv K V).injective
  rw [hD]
  apply b.ext
  intro i
  rw [Basis.constr_basis, hb]
  exact hE i

end WP.AlgebraicGeometry.MarkedCurves.PencilSlice
