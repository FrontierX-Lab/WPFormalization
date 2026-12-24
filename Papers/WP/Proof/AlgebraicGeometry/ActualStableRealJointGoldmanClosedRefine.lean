import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanClosedValue

/-! Deck transport and refinement of lifted regions in the physical group. -/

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

open WP.V5.CutFillingNonsimple
namespace Shore

variable (R : CofiniteSurfaceGroup) (l : SL2Lift (Deck R.val))
  (F : Finset (Classes.Primitive l.group))

theorem translate_region (z : ℍ) (hz : z ∈ cutOpen l.group F) (t : l.group) :
    l.equivalence t • cutComponent l.group F z = cutComponent l.group F (t • z) := by
  change (fun w : ℍ => (l.equivalence t : PSL2) • w) '' _ = _
  rw [show (fun w : ℍ => (l.equivalence t : PSL2) • w) = (fun w : ℍ => t • w)
    from funext (lift_action R.val l t)]
  exact FiniteCut.image_cutComponent l.group F t z hz

theorem restrict_stabilizer {G : Finset (Classes.Primitive l.group)} (hG : G ⊆ F)
    (z : ℍ) (hz : z ∈ cutOpen l.group F) (d : Deck R.val)
    (hd : d • cutComponent l.group F z = cutComponent l.group F z) :
    d • cutComponent l.group G z = cutComponent l.group G z := by
  obtain ⟨t,rfl⟩ := l.equivalence.surjective d
  rw [translate_region R l F z hz] at hd
  rw [translate_region R l G z (cutOpen_antitone l.group hG hz)]
  have ht := mem_cutComponent l.group F (t • z) ((cutOpen_invariant l.group F t z).mpr hz)
  rw [hd] at ht
  exact (connectedComponentIn_eq
    (connectedComponentIn_mono z (cutOpen_antitone l.group hG) ht)).symm

theorem deck_region (z : ℍ) (h : Deck (cutSurface R.val l F z) ≤ Deck R.val)
    (u : Deck (cutSurface R.val l F z)) :
    Subgroup.inclusion h u • cutComponent l.group F z = cutComponent l.group F z := by
  have ha : Subgroup.inclusion h u ∈ cutStabilizer R.val l F z := by
    obtain ⟨b,hb,hv⟩ := u.property
    exact (show b = Subgroup.inclusion h u from Subtype.ext hv) ▸ hb
  rw [cut_stabilizer,MulAction.mem_stabilizer_iff] at ha
  exact ha

end Shore

end Physical.Holonomy.Goldman.Periods
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
