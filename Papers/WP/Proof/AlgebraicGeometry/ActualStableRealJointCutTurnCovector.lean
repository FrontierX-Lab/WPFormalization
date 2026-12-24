import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutTurnConnection
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutTurnGenerator

/-! Invariant connections on the finite-dimensional length and twist chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open WP.Geometry.Cohomology Filter MeasureTheory Set
open scoped Topology ContDiff Real

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Surgery

open ComplexEtale Boundary
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint

variable {d : ℕ}
local notation "V" => RealModel d

variable {A : RealModel d →L[ℝ] RealModel d}
    {b : RealModel d → RealModel d →L[ℝ] ℝ} {x : RealModel d} {U : Set (RealModel d)}
local notation "Cov" => V →L[ℝ] ℝ

local notation "Met" => V →L[ℝ] (Cov)
variable {Q : RealModel d → RealModel d →L[ℝ] RealModel d →L[ℝ] ℝ}

def covector (A : V →L[ℝ] V) (Q : V → Met) (x : V) : Cov :=
  (Q x (A x) (A x))⁻¹ • Q x (A x)

theorem covector_unit (h : 0 < Q x (A x) (A x)) : covector A Q x (A x) = 1 := by
  simp [covector, h.ne']

theorem covector_regular (hQ : ContDiffAt ℝ ∞ Q x) (h : 0 < Q x (A x) (A x)) :
    ContDiffAt ℝ ∞ (covector A Q) x := by
  have ht : ContDiffAt ℝ ∞ (fun y => Q y (A y)) x := hQ.clm_apply A.contDiff.contDiffAt
  exact ((ht.clm_apply A.contDiff.contDiffAt).inv h.ne').smul ht

theorem covector_change {B R y} (D : V →L[ℝ] V) (ht : D (A x) = (B : V →L[ℝ] V) y)
    (hg : ∀ u v, (R : V → Met) y (D u) (D v) = Q x u v) (v : V) :
    covector B R y (D v) = covector A Q x v := by
  simp only [covector,← ht,hg,smul_apply]

theorem moved_periodic (h : ∀ v, A (A v) = 0)
    (ht : ∀ t u v, Q (linearTurn A 1 (linearTurn A t x))
      (linearTurn A 1 u) (linearTurn A 1 v) = Q (linearTurn A t x) u v) :
    Function.Periodic (moved A (covector A Q) x) 1 := by
  intro t
  refine ContinuousLinearMap.ext fun v => ?_
  simp only [moved,ContinuousLinearMap.comp_apply, add_comm t (1 : ℝ), ← turn_sum h]
  exact covector_change _ (turn_speed h 1 _).symm (ht t) _

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Surgery
