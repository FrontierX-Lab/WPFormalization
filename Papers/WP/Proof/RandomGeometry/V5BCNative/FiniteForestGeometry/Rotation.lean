import Papers.WP.Proof.RandomGeometry.V5BCNative.TriangleCycle.SidePoints
import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteAnySidePriorProposal.Representation

/-! The existing literal triangle cycle and its actual side permutation.
There is no arbitrary per-piece chart/isometry. -/
noncomputable section
open MeasureTheory Set
namespace WP.V5.Brownian.BC.FiniteForestGeometry
open Common VertexRoot FiniteAnySidePriorProposal
open WP.V5.Brownian.BC.Geometry CyclicReroot

def portRotation (r : Fin 3) : Fin 3 ≃ Fin 3 := (finRotate 3).symm^r.val

lemma portRotation_apply (r j : Fin 3) : portRotation r j=turnSide r j := by
  simp only [portRotation,Equiv.Perm.coe_pow,turnSide]

def rotationEquiv (r : Fin 3) : Triangle ≃ Triangle := triangleCycle^r.val

lemma rotation_apply (r : Fin 3) (z : Triangle) :
    rotationEquiv r z=triangleCycle^[r.val] z := by
  simp only [rotationEquiv,Equiv.Perm.coe_pow]

lemma rotation_side (r j : Fin 3) (t : ℝ) :
    rotationEquiv r (triangleSide j t)=triangleSide (turnSide r j) t := by
  have hi : ∀ n : ℕ, triangleCycle^[n] (triangleSide j t)=
      triangleSide ((finRotate 3).symm^[n] j) t := by
    intro n
    induction n with
    | zero => rfl
    | succ n hn =>
      rw [Function.iterate_succ_apply',hn,triangleCycle_triangleSide,Function.iterate_succ_apply']
  rw [rotation_apply]
  exact hi r.val

lemma rotation_isometry (r : Fin 3) : Isometry (rotationEquiv r) := by
  have hi : ∀ n : ℕ, Isometry (triangleCycle^[n]) := by
    intro n
    induction n with
    | zero => exact isometry_id
    | succ n hn =>
      simpa only [Function.iterate_succ'] using triangleCycle_isometry.comp hn
  simpa only [rotationEquiv,Equiv.Perm.coe_pow] using hi r.val

lemma rotation_area (r : Fin 3) : MeasurePreserving (rotationEquiv r) triangleArea triangleArea := by
  simpa only [rotationEquiv,Equiv.Perm.coe_pow] using triangleCycle_measurePreserving.iterate r.val

lemma turnSide_add (r j k : Fin 3) : turnSide r (j+k)=turnSide r j+k := by
  revert r j k
  decide

lemma turnSide_zero_forces (r : Fin 3) (hr : turnSide r 0=0) : r=0 := by
  have hh : ∀ s : Fin 3, turnSide s 0=0 → s=0 := by decide
  exact hh r hr

end WP.V5.Brownian.BC.FiniteForestGeometry
