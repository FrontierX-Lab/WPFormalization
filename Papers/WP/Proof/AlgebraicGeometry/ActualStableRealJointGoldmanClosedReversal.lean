import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanClosedPhysical
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanClosedTransport
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanClosedPair
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanMirrorCuff

/-! The geometric reflection negates the closed Goldman total. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter WP.Geometry.Cohomology
open scoped Topology ContDiff ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource

namespace Physical.Holonomy.Goldman.Periods

open Pieces Pieces.Moving.FibreIntegral Physical.Liouville BorderedWP Origin
open scoped Matrix.Norms.Elementwise


open WP WP.External WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal
  WP.V5.Local.ConformalWitness.ScreenedFiniteCap
open WP.V5.Local.CoreMarking WP.V5.Local.CoreCover WP.V5.Local.CuspLabels
open WP.V5.Stage1.DisjointCarriers WP.V5.Stage1.CoherentLift WP.V5.Spectral.ActualCuspCountProof
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.MarkedCut
open WP.Geometry.HyperbolicCusps
open scoped UpperHalfPlane MatrixGroups

open WP.V5.ActualCutFibre WP.V5.ReindexedCut WP.External.HyperbolicPacking
open FiniteCut.GlobalFactory WP.V5.Local.Statements WP.V5.Local.BorderedSource

open WP.V5.Task2.CriticalMoving.Joint (lift_action)
open scoped Pointwise

namespace Shore
variable {R : CofiniteSurfaceGroup} {n : ℕ} {P : PeripheralSystem R.val n}
open WP.V5.Local.MarkedReference
local notation "Word" => Deck R.val
variable (f : Deck R.val → Deck R.val → ℝ)
  (hf : ∀ a b c, barBoundary f a b c = 0)


variable {g : ℕ} {D : ReferencePants R P g} {j : Fin (WP.dimension g n)}
set_option quotPrecheck false
local notation "U" => componentRegion (D.axis j) (D.sides j).left
local notation "W" => componentRegion (D.axis j) (D.sides j).right

include hf in
theorem mirror_total (e : MulAut (Deck R.val)) (h : Reflection.CuffReversal D e)
    (A : Cut D j) (hA : ends A = []) :
    total (fun u v => f (e u) (e v)) A = -total f A := by
  let l := classicalLift (Deck R.val) R.val.property.2
  let _ : DiscreteTopology l.group := classicalLift_discrete (Deck R.val) R.val.property.2
  let _ : IsCancelSMul l.group ℍ := classicalLift_free (Deck R.val) R.val.property.2
  obtain ⟨Z,hZ⟩ := axis_family f hf (D.axis j) (D.simple j) l P
  have hp := physical_primitive f (D.axis j) l Z hZ
  have hl := hp (D.sides j).left
  have hr := hp (D.sides j).right
  obtain ⟨b,T,hT,he,hL,hR⟩ := h j
  let t := MulAut.conj b * e
  have hl' := move_region f («U» := U) (Z := Z) t T hT (hL.symm ▸ hl)
  have hr' := move_region f («U» := W) (Z := Z) t T hT (hR.symm ▸ hr)
  rw [inner_total f hf e A hA b,closed_value _ A hA hl' hr',closed_value f A hA hl hr]
  dsimp only [t]
  rw [hR,hL,he]
  have ht := OnRegion.inverse f hl.1 (D.axis j).deck ((D.sides j).edgeLeft (seamWord (D.sides
    j)).property)
  have ht' := OnRegion.inverse f hr.1 (D.axis j).deck ((D.sides j).edgeRight (seamWord (D.sides
    j)).property)
  linarith only [ht,ht']

end Shore

end Physical.Holonomy.Goldman.Periods
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
