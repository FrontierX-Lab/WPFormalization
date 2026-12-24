import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanClosedRegion
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanPointedPrimitive

/-! The marked deck group gives a splitting over each genuine chamber. -/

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
variable {R : CofiniteSurfaceGroup}
local notation "Word" => Deck R.val
variable (f : Deck R.val → Deck R.val → ℝ)
  (hf : ∀ a b c, barBoundary f a b c = 0)


include hf in
theorem pointed_region {T : CofiniteSurfaceGroup} {k : ℕ} (Q : PeripheralSystem T.val k)
    (hk : 0 < k) (U : Set ℍ) (H : Deck T.val ≃* MulAction.stabilizer (Deck R.val) U) :
    ∃ z, OnRegion f U z := by
  classical
  let K := MulAction.stabilizer (Deck R.val) U
  let q := K.subtype.comp H.toMonoidHom
  let t (a b : Deck T.val) := f (q a) (q b)
  have ht (a b c : Deck T.val) : barBoundary t a b c = 0 := by
    simp only [barBoundary,t,map_mul]
    exact hf _ _ _
  obtain ⟨w,hw⟩ := pointed_primitive Q hk t ht
  let z (a : Deck R.val) := if ha : a ∈ K then w (H.symm ⟨a,ha⟩) else 0
  have he (a : Deck T.val) : z (q a) = w a := by
    unfold z
    rw [dite_eq_left (show q a ∈ K from (H a).property)]
    exact congrArg w (H.symm_apply_apply _)
  refine ⟨z,fun a b ha hb => ?_⟩
  obtain ⟨x,hx⟩ := H.surjective ⟨a,ha⟩
  obtain ⟨y,hy⟩ := H.surjective ⟨b,hb⟩
  rw [← show q x = a from congrArg Subtype.val hx,← show q y = b from congrArg Subtype.val hy,
    ← map_mul,he,he,he]
  exact congrFun (congrFun hw x) y

theorem covered_region (l : SL2Lift (Deck R.val)) [DiscreteTopology l.group]
    [IsCancelSMul l.group ℍ] (F : Finset (Classes.Primitive l.group))
    (z : ℍ) (hz : z ∈ cutOpen l.group F) :
    ∃ (v : Components l.group F) (d : Deck R.val), d • cutComponent l.group F z =
      cutComponent l.group F (GlobalFactory.lift l.group F v) := by
  have h : OrbitSurface.projection l.group z ∈ ⋃ v, componentImage l.group F v := by
    rw [componentImages_cover]
    exact hz
  obtain ⟨v,x,hx,hx'⟩ := mem_iUnion.mp h
  obtain ⟨a,ha⟩ := (OrbitSurface.projection_eq_iff l.group x z).mp hx'
  have he : a⁻¹ • z = x := inv_smul_eq_iff.mpr ha.symm
  refine ⟨v,l.equivalence a⁻¹,?_⟩
  change (fun y : ℍ => (l.equivalence a⁻¹ : PSL2) • y) '' cutComponent l.group F z = _
  rw [show (fun y : ℍ => (l.equivalence a⁻¹ : PSL2) • y) = (fun y : ℍ => a⁻¹ • y)
    from funext (lift_action R.val l a⁻¹),FiniteCut.image_cutComponent l.group F a⁻¹ z hz,he]
  exact (connectedComponentIn_eq hx).symm

end Shore

end Physical.Holonomy.Goldman.Periods
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
