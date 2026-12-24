import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanShoreTransport

/-! The deck group of the translated native component is the actual component stabilizer. -/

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


variable (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ))
    (F : Finset (Classes.Primitive l.group)) (z : ℍ)

theorem cut_stabilizer :
    cutStabilizer Γ l F z = MulAction.stabilizer (Deck Γ) (cutComponent l.group F z) := by
  ext d
  rw [cutStabilizer,Subgroup.mem_map_equiv, pieceStabilizer,
    MulAction.mem_stabilizer_iff, MulAction.mem_stabilizer_iff]
  let U := cutComponent l.group F z
  have hAction : (l.equivalence.symm d) • U = d • U := by
    change (fun x : ℍ => ((l.equivalence.symm d : l.group) : SL(2, ℝ)) • x) '' U =
      (fun x : ℍ => (d : PSL2) • x) '' U
    apply congrArg (fun g : ℍ → ℍ => g '' U)
    funext x
    rw [← lift_action Γ l, l.equivalence.apply_symm_apply]
  change (l.equivalence.symm d) • U = U ↔ d • U = U
  rw [hAction]

theorem translated_stabilizer (h : Deck (cutSurface Γ l F z) ≤ Deck Γ)
    (a : PSLAxis Γ) (c : CutComponent a) (d : Deck Γ)
    (he : componentRegion a c = d • cutComponent l.group F z) :
    ∃ H : Deck (cutSurface Γ l F z) ≃* componentStabilizer a c,
      ∀ b, (H b).val = d * Subgroup.inclusion h b * d⁻¹ := by
  let E : Deck (cutSurface Γ l F z) ≃* cutStabilizer Γ l F z :=
    ((cutStabilizer Γ l F z).equivMapOfInjective (Deck Γ).subtype Subtype.val_injective).symm
  let K := MulEquiv.subgroupCongr (cut_stabilizer Γ l F z)
  refine ⟨(E.trans K).trans (MulAction.stabilizerEquivStabilizer he), ?_⟩
  intro b
  have hb : (E b).val = Subgroup.inclusion h b := by
    apply Subtype.ext
    exact congrArg (fun e : Deck (cutSurface Γ l F z) => (e : PSL2)) (E.symm_apply_apply b)
  rw [← hb]
  rfl

end Shore

end Physical.Holonomy.Goldman.Periods
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
