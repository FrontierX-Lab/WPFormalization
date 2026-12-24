import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointPhysicalExitFree

/-! Labelled pants on the reference surface, including when both ends are cusps. -/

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
variable {S : Fixed} {r d : ℕ} {w : S.Words} {a : Fin r → PSLAxis S.Source.val}


open MeasureTheory Filter
variable {E : Type} [MeasurableSpace E] {μ : Measure E} {D : E → Description}
    {w : S.Words} {pr : ℝ × ℝ → E}

namespace Placement
variable (A : Placement S μ D w pr) (hp : Measurable pr)
    (ha : FreeOn (S := S) (MulAction.stabilizer S.G w))

include ha in
theorem fibre_of_free : ∀ᵐ t ∂μ, Fibre (S := S) (MulAction.stabilizer S.G w) (D t)
    (A.ρ.map (fun c => A.p (t,c))) := by
  filter_upwards [A.pieces] with t ht
  obtain ⟨m,r,Z,x,hx,f,hf,⟨K⟩⟩ := ht
  rw [hx]
  refine ⟨m,r,Z,x,rfl,Equiv.ofBijective K.index ⟨K.index_injective,K.index_surjective ha⟩,
    K.offset,(fun u => A.p (t,f u)),?_,K.index_action⟩
  have h : Measurable (fun c => A.p (t,c)) := A.chart.measurable.comp measurable_prodMk_left
  exact (show MeasurePreserving (fun c => A.p (t,c)) A.ρ _ from ⟨h,rfl⟩).comp hf

def cutOfFree (A : Placement S μ D w pr) (hp : Measurable pr)
    (ha : FreeOn (S := S) (MulAction.stabilizer S.G w)) : Cut S μ D where
  H := MulAction.stabilizer S.G w
  read y := pr (readWords (S := S) y w)
  measurable := hp.comp (read_measurable w)
  invariant a y := congrArg pr (read_fixed w a y)
  C := A.C
  ρ := A.ρ
  p := A.p
  chart := A.chart
  right := A.right
  fibre := A.fibre_of_free ha

end Placement

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed
