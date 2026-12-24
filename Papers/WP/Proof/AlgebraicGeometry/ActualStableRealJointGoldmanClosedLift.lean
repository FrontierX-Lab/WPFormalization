import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanClosedAtlas
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanAnnulusCovering

/-! Every ordinary fibre chart has a continuous lift to the reference plane in the closed case. -/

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
open Metric Function
open Physical Physical.SmoothCurves Physical.Boundary
open Forget.Fibre Surface Weighted Filling Developing
open WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Stage1 WP.V5.Spectral.FilledWeightCocycle
open scoped Manifold

variable {R : CofiniteSurfaceGroup} (P : PeripheralSystem R.val 0)
  {X : Type} [TopologicalSpace X] (E : CompleteSurface R.val ≃ₜ X)

include P in
theorem complete_range : range (E ∘ referenceProjection R) = univ :=
  eq_univ_of_forall fun y => (reference_range P E y).mp fun i => Fin.elim0 i

include P in
theorem complete_open : IsOpenMap (E ∘ referenceProjection R) := by
  have ho : IsOpen (range (E ∘ referenceProjection R)) := (complete_range P E).symm ▸ isOpen_univ
  exact ho.isOpenMap_subtype_val.comp (reference_cover R E).isOpenMap

include P in
theorem complete_lift {r : ℝ} (hr : 0 < r) (f : ℂ → X)
    (hc : ∀ z ∈ ball (0 : ℂ) r, ContinuousAt f z) :
    ∃ b : ℂ → ℍ, ∀ z ∈ ball (0 : ℂ) r,
      ContinuousAt b z ∧ E (referenceProjection R (b z)) = f z := by
  let B := ball (0 : ℂ) r
  let _ : ContractibleSpace B := Metric.contractibleSpace_ball hr
  let _ : LocallyPathConnectedSpace B := isOpen_ball.locallyPathConnectedSpace
  let F := E ∘ referenceProjection R
  have he (z : ℂ) : f z ∈ range F := (complete_range P E).symm ▸ mem_univ _
  let u : C(B,range F) :=
    ⟨fun z => ⟨f z,he z⟩,(continuousOn_iff_continuous_domRestrict.mp
      (show ContinuousOn f B from fun z hz => (hc z hz).continuousWithinAt)).subtype_mk _⟩
  obtain ⟨x,hx⟩ := he 0
  let o := (⟨0,mem_ball_self hr⟩ : B)
  obtain ⟨L,⟨_,hL⟩,_⟩ := (reference_cover R E).existsUnique_continuousMap_lifts
    u o x (Subtype.ext hx)
  let b := Function.extend (Subtype.val : B → ℂ) L (fun _ => UpperHalfPlane.I)
  have hb (z : B) : b z = L z := Subtype.val_injective.extend_apply _ _ _
  have hs : ContinuousOn b B := continuousOn_iff_continuous_domRestrict.mpr
    (L.continuous.congr fun z => (hb z).symm)
  refine ⟨b,fun z hz => ⟨hs.continuousAt (isOpen_ball.mem_nhds hz),?_⟩⟩
  let t := (⟨z,hz⟩ : B)
  change F (b t) = f t
  rw [hb]
  exact congrArg Subtype.val (congrFun hL t)

end Shore

end Physical.Holonomy.Goldman.Periods
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
