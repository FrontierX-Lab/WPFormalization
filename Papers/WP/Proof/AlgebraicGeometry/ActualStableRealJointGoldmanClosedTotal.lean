import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanClosedJump

/-! The total on a closed surface is independent of the supporting pants edge. -/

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


variable {g : ℕ} {P₀ : PeripheralSystem R.val 0} {D : ReferencePants R P₀ g}
  {j k : Fin (WP.dimension g 0)}

set_option maxHeartbeats 1500000 in
-- Compare the two primitive systems on their common genuine fine cut.
include hf in
theorem closed_total (A : Cut D j) (hA : ends A = []) (B : Cut D k) (hB : ends B = []) :
    total f A = total f B := by
  let l := classicalLift (Deck R.val) R.val.property.2
  let _ : DiscreteTopology l.group := classicalLift_discrete (Deck R.val) R.val.property.2
  let _ : IsCancelSMul l.group ℍ := classicalLift_free (Deck R.val) R.val.property.2
  have h : WP.V5.Local.CutTree.IsSimpleCut R.val D.axis := ⟨D.simple,D.disjoint⟩
  let κ := prescribedNativeTuple R.val l D.axis
  let hκ := prescribedNativeTuple_simple_disjoint R.val l D.axis h
  let hfin := actual_reference_native_finite_area R l
  obtain ⟨Z,hZ⟩ := axis_family f hf (D.axis j) (D.simple j) l P₀
  obtain ⟨W,hW⟩ := axis_family f hf (D.axis k) (D.simple k) l P₀
  have hp := physical_primitive f (D.axis j) l Z hZ
  have hq := physical_primitive f (D.axis k) l W hW
  obtain ⟨hc,u,hw,hu⟩ := singleton_waist_alignment R.val l (D.axis j)
  obtain ⟨hd,v,ht,hv⟩ := singleton_waist_alignment R.val l (D.axis k)
  have ha := cost_jump R l κ hκ.1 hκ.2.1 hκ.2.2 hfin P₀ f hf j Z hZ
    (D.axis j) (D.sides j) hc u hw hu hp
  have hb := cost_jump R l κ hκ.1 hκ.2.1 hκ.2.2 hfin P₀ f hf k W hW
    (D.axis k) (D.sides k) hd v ht hv hq
  rw [closed_value f A hA (hp _) (hp _),closed_value f B hB (hq _) (hq _)]
  exact ha.symm.trans ((same_cost R l κ hκ.1 hκ.2.1 hκ.2.2 hfin P₀ f j k Z W hZ hW).trans hb)

end Shore

end Physical.Holonomy.Goldman.Periods
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
