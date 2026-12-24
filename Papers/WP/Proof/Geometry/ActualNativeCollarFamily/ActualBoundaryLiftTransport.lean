import Papers.WP.Proof.Geometry.ActualCallerTrialDescent.ActualCallerBandFibres

/-! Actual child-deck transport between two original lifts of the SAME class
identifies their genuine physical boundary component. This retains the real
caller and every original boundary label. -/

noncomputable section

open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.FermiCollar

open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut ConvexDomain Axial

theorem actual_boundary_component_eq_of_lift_transport (Gamma : Subgroup SL(2, ℝ))
    [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]
    (F : Finset (Classes.Primitive Gamma)) (z : ℍ)
    (i j : BoundaryCutLift Gamma F z) (hc : i.val.1.val = j.val.1.val)
    (eta : pieceGroup Gamma F z)
    (hdelta : (eta : SL(2, ℝ)) * (i.val.2 : SL(2, ℝ)) = (j.val.2 : SL(2, ℝ))) :
    boundaryCutLiftComponent Gamma F z i = boundaryCutLiftComponent Gamma F z j := by
  let K := pieceGroup Gamma F z
  let C := pieceDomain Gamma F z
  let P := liftFrame Gamma i.val.1.val i.val.2
  let Q := liftFrame Gamma j.val.1.val j.val.2
  have hframe : (eta : SL(2, ℝ)) * P = Q := by
    dsimp only [P, Q, liftFrame]
    rw [← hc, ← mul_assoc, hdelta]
  have hpoint : boundaryCutLiftPoint Gamma F z i = boundaryCutLiftPoint Gamma F z j := by
    apply Subtype.ext
    apply Subtype.ext
    change OrbitSurface.projection K (conjugateAxis P 0) =
      OrbitSurface.projection K (conjugateAxis Q 0)
    rw [← hframe]
    simpa only [conjugateAxis, mul_smul, Subgroup.smul_def] using
      (OrbitSurface.projection_smul K eta (conjugateAxis P 0)).symm
  exact congrArg (fun q : boundary K C => ConnectedComponents.mk q) hpoint

end WP.V5.Stage1.FermiCollar
