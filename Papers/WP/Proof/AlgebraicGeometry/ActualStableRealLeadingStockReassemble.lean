import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingStockResponseAll

/-! A trivalent root is the unique unrecorded coordinate. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function
open scoped UpperHalfPlane MatrixGroups

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed

open WP.V5.GenuineChildCut WP.V5.CutComponentFamily WP.V5.Local.CutTree
open WP WP.External WP.External.HyperbolicPacking WP.V5.Stage1.DisjointCarriers
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.CoreMarking
open WP.V5.Local.BorderedSource WP.V5.Local.WPSource WP.V5.Local.MarkedReference
open WP.V5.Local.CuspLabels WP.V5.ReindexedCut WP.V5.ActualCutFibre WP.V5.BoundaryRelabelProposal
open WP.V5.Spectral.ActualCuspCountProof
open WP.V5.Stage1.CoherentLift WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut MarkedCut GlobalFactory
open ConvexDomain PhysicalCuspLabels
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicModel.CompleteFiniteType
open WP.Geometry.HyperbolicGaussBonnet
open WP.Topology.StandardOrientable

open WP.Geometry.HyperbolicGaps.Normal.BasedPair

open WP.V5.Local.CutNielsen WP.V5.Local.BasedCarrier WP.V5.Local.Statements
namespace Trinion.Stock

open MeasureTheory
variable {n r m : ℕ} {D : MulticurveCutData n r} {Z : Fin m → Fixed}
local notation "X" => (fun j => PositiveFNDomain (D.genus j) (D.boundaryCount j))

theorem reassemble (B : Parts D Z) (p : CutFNPositiveChildren D) (y : labels Z)
    (h : ∀ i, p (B.index (B.root.succAbove i)) = B.children y i) :
    p = B.assemble y := by
  let T := fun j => (X) (B.index j)
  let a := MeasurableEquiv.piCongrLeft X B.index
  let b := MeasurableEquiv.piFinSuccAbove T B.root
  change p = a (b.symm (B.base,B.children y))
  apply a.symm.injective
  rw [a.symm_apply_apply]
  apply b.injective
  rw [b.apply_symm_apply]
  refine Prod.ext ?_ (funext h)
  apply (coordinateCast B.pants B.cuffs).injective
  have h0 : IsEmpty (Fin (pantsDimension 0 3)) := by
    rw [show pantsDimension 0 3 = 0 by decide]
    infer_instance
  apply Subtype.ext
  apply Prod.ext <;> funext i <;> exact isEmptyElim i

end Trinion.Stock
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed
