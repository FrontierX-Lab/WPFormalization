import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointHodgeFunctor
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointHodgeRestriction

import Mathlib.LinearAlgebra.Matrix.Basis

/-! Dual transitions of the actual native H¹, including their behaviour on a further chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.ProjectiveH1
open WP.AlgebraicGeometry.CurveGenus
open scoped TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves.Hodge

universe u

variable {K L M : Type u} [CommRing K] [CommRing L] [CommRing M]
    {X Y Z : Scheme.{u}} {q : X ⟶ Spec (CommRingCat.of K)}
    {p : Y ⟶ Spec (CommRingCat.of L)} {r : Z ⟶ Spec (CommRingCat.of M)}
    {g : Y ⟶ X} {f : Z ⟶ Y} {i : Z ⟶ X} {d : ℕ}

abbrev Primal (d : ℕ) (q : X ⟶ Spec (CommRingCat.of K)) :=
  Module.Basis (Fin d) K (nativeAffineStructureCohomology q 1)

def transition (s t : Primal d q) : Matrix (Fin d) (Fin d) K :=
  s.dualBasis.toMatrix t.dualBasis

theorem transition_apply (s t : Primal d q) (a b : Fin d) :
    transition s t a b = t.repr (s a) b := by
  rw [transition, Module.Basis.toMatrix_apply, Module.Basis.dualBasis_repr,
    Module.Basis.dualBasis_apply]

theorem transition_self (s : Primal d q) : transition s s = 1 :=
  s.dualBasis.toMatrix_self

theorem transition_inverse (s t : Primal d q) :
    transition s t * transition t s = 1 :=
  s.dualBasis.toMatrix_mul_toMatrix_flip _

theorem transition_triple (s t v : Primal d q) :
    transition s t * transition t v = transition s v :=
  s.dualBasis.toMatrix_mul_toMatrix t.dualBasis _

variable [Algebra K L] [Module.Flat K L] [CompactSpace X]
    [IsAffineHom (pullback.diagonal (terminal.from X))]
    (H : IsPullback g p q (Spec.algebraMap K L))

def move (s : Primal d q) : Primal d p :=
  (s.baseChange L).map (nativeStructureH1_affineFlatChange H)

theorem move_apply (s : Primal d q) (a : Fin d) :
    move H s a = native H (s a) := by
  rw [move, Module.Basis.map_apply, Module.Basis.baseChange_apply]

theorem transition_move (s t : Primal d q) :
    transition (move H s) (move H t) = (transition s t).map (algebraMap K L) := by
  ext a b
  rw [transition_apply, Matrix.map_apply, transition_apply]
  let e := nativeStructureH1_affineFlatChange H
  rw [move,move,Module.Basis.map_apply]
  change (t.baseChange L).repr (e.symm (e ((s.baseChange L) a))) b = _
  rw [LinearEquiv.symm_apply_apply,Module.Basis.baseChange_apply,
    Module.Basis.baseChange_repr_tmul,Algebra.smul_def,mul_one]

variable [Algebra L M] [Algebra K M] [Module.Flat L M] [Module.Flat K M] [CompactSpace Y]
    [IsAffineHom (pullback.diagonal (terminal.from Y))]
    (G : IsPullback f r p (Spec.algebraMap L M)) (J : IsPullback i r q (Spec.algebraMap K M))

theorem move_comp (e : f ≫ g = i) (s : Primal d q) :
    move G (move H s) = move J s := by
  ext a
  rw [move_apply,move_apply,move_apply]
  exact native_comp H G J e (s a)

end WP.AlgebraicGeometry.MarkedCurves.Hodge
