import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFaceFinite

/-! Convergence of the normalized approximants by dominated convergence. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Filter MeasureTheory Function
open scoped ENNReal Topology UpperHalfPlane MatrixGroups

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Face

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource WP.V5.Local.Joint WP.V5.Local.Statements
open WP.V5.GenuineChildCut WP.V5.BoundaryRelabelProposal WP.V5.Stage1.CoherentLift
open Leading


namespace Opening

variable {S : Fixed} (T : Opening S)

local notation "Z" => PositiveFNDomain S.g S.n
local notation "m" => positiveCoordinateMeasure S.g S.n

variable {J : Type} (D : J → S.Decomposition)

variable [Fintype J]

theorem tendsto_part (j : J) (z : Z) (t : Trim S.g S.n) :
    Tendsto (fun k => part (T.surface (T.step k)) D t.w j z)
      atTop (𝓝 (part S D t.w j z)) := by
  have hc := ((T.continuous_count D j z t).tendsto T.origin).comp T.tendsto
  have hi := ((tendsto_const_nhds (x := (1 : ℝ≥0∞))).max hc).inv
  refine ENNReal.Tendsto.mul (tendsto_const_nhds (x := t.w z)) (Or.inr ?_)
    hi (Or.inr ((t.bound z).trans_lt ENNReal.one_lt_top).ne)
  exact ENNReal.inv_ne_top.mpr (zero_lt_one.trans_le (le_max_left _ _)).ne'

theorem tendsto_approx (t : Trim S.g S.n) :
    Tendsto (fun k => approx (T.surface (T.step k)) D t.w)
      atTop (𝓝 (approx S D t.w)) := by
  unfold approx
  refine tendsto_finsetSum _ fun j _ => ?_
  exact tendsto_lintegral_of_dominated_convergence t.w
    (fun k => measurable_part (T.surface (T.step k)) D t.continuous.measurable j)
    (fun k => Eventually.of_forall fun z => part_le (T.surface (T.step k)) D t.w j z)
    t.integrable (Eventually.of_forall (fun z => T.tendsto_part D j z t))

end Opening


end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Face
