import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutTurnLinear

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


def generatorAt (i : Fin d) : V →L[ℝ] V :=
  (ContinuousLinearMap.proj (ordered d (.inl i)) : V →L[ℝ] ℝ).smulRight (twist i)

theorem generatorAt_apply (i : Fin d) (x : V) :
    generatorAt i x = x (ordered d (.inl i)) • twist i := rfl

theorem generatorAt_pair (i j : Fin d) (x : V) :
    generatorAt i (generatorAt j x) = 0 := by
  simp [generatorAt_apply, twist, frame_apply, Pi.basisFun_apply]

theorem generatorAt_length (i j : Fin d) (s : ℝ) (x : V) :
    linearTurn (generatorAt i) s x (ordered d (.inl j)) = x (ordered d (.inl j)) := by
  simp [turn_read, generatorAt_apply, twist, frame_apply, Pi.basisFun_apply]

theorem generatorAt_period (i : Fin d) (t : ℝ) (hx : 0 < x (ordered d (.inl i))) :
    waistAngle i (linearTurn (generatorAt i) t x) = waistAngle i x + t := by
  rw [waistAngle, generatorAt_length]
  simp [turn_read, generatorAt_apply, twist, frame_apply, Pi.basisFun_apply, waistAngle,
    add_div, hx.ne']

theorem generatorAt_add (i : Fin d) (s : ℝ) (x : V) :
    linearTurn (generatorAt i) s x = x + (s * x (ordered d (.inl i))) • twist i := by
  rw [turn_read, generatorAt_apply, mul_smul]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Surgery
