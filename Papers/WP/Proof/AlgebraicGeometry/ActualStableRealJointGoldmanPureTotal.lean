import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualPartialCutHigherIntersection
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanSharedTotal
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanClosedTotal
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanMarkedCut

/-! Connectivity of marked pants decompositions compares arbitrary closed Goldman cuts. -/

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
variable {R : CofiniteSurfaceGroup} {P : PeripheralSystem R.val 0}
open WP.V5.Local.MarkedReference
local notation "Word" => Deck R.val
variable (f : Deck R.val → Deck R.val → ℝ)
  (hf : ∀ a b c, barBoundary f a b c = 0)


variable {g : ℕ} {D E : ReferencePants R P g} {j k : Fin (WP.dimension g 0)}

theorem pure_cut (D : ReferencePants R P g) (i : Fin (WP.dimension g 0)) :
    ∃ A : Cut D i, ends A = [] := by
  obtain ⟨A,_,h⟩ := marked_cut D i (fun z => Fin.elim0 z)
  exact ⟨A,List.length_eq_zero_iff.mp h⟩

theorem pure_shared (l : SL2Lift (Deck R.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (h : OriginalGeometricPantsMove l D E) :
    ∃ i k, curveTrace (D.axis i) = curveTrace (E.axis k) := by
  have hd : 1 < pantsDimension g 0 := by
    have hu := D.stable
    unfold WP.Stable at hu
    unfold pantsDimension
    omega
  have hm (i : Fin (pantsDimension g 0)) : ∃ j : Fin (pantsDimension g 0), j ≠ i := by
    by_cases hi : i.val = 0
    · exact ⟨⟨1,hd⟩,fun h => one_ne_zero ((congrArg Fin.val h).trans hi)⟩
    exact ⟨⟨0,by omega⟩,fun h => hi (congrArg Fin.val h.symm)⟩
  cases h with
  | reorder σ ht =>
    let i : Fin (pantsDimension g 0) := ⟨0,by omega⟩
    exact ⟨σ i,i,(ht i).symm⟩
  | torus i ht _ _ =>
    obtain ⟨r,hr⟩ := hm i
    exact ⟨r,r,ht ⟨r,hr⟩⟩
  | fourEnded i ht _ _ _ _ _ _ _ =>
    obtain ⟨r,hr⟩ := hm i
    exact ⟨r,r,ht ⟨r,hr⟩⟩

include hf in
theorem pure_total (A : Cut D j) (hA : ends A = []) (B : Cut E k) (hB : ends B = []) :
    total f A = total f B := by
  let l := classicalLift (Deck R.val) R.val.property.2
  let _ : DiscreteTopology l.group := classicalLift_discrete (Deck R.val) R.val.property.2
  let _ : IsCancelSMul l.group ℍ := classicalLift_free (Deck R.val) R.val.property.2
  have h := actual_geometric_reference_pants_paths l D E
  induction h generalizing k with
  | refl => exact closed_total f hf A hA B hB
  | @tail D' E' _ h ih =>
    obtain ⟨a,b,ht⟩ := pure_shared l h
    obtain ⟨U,hU⟩ := pure_cut D' a
    obtain ⟨V,hV⟩ := pure_cut E' b
    exact (ih U hU).trans ((shared_total f hf U hU V hV ht).trans (closed_total f hf V hV B hB))

end Shore

end Physical.Holonomy.Goldman.Periods
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
