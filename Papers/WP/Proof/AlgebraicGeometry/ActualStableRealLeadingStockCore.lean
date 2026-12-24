import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingPolarRecursion
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualMixedPantsCofiniteFineCut
import Papers.WP.Proof.Local.CoreMarking.Admissible
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalInheritedSiblingCut
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalInternalCuffMatchedMarking
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalInternalCuffCoordinateReadout

/-! Carry the stock child decomposition into the open parent chamber. -/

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

private theorem carry {U V : SurfaceGroup} {m : ℕ} {a : Fin m → PSLAxis U}
    (h : U = V) (ha : IsSimpleCut U a) :
    ∃ c : Fin m → PSLAxis V, IsSimpleCut V c ∧
      ∀ i, (c i).axis = (a i).axis ∧ ((c i).deck : PSL2) = ((a i).deck : PSL2) := by
  cases h
  exact ⟨a,ha,fun _ => ⟨rfl,rfl⟩⟩

theorem core_cut {R : CofiniteSurfaceGroup} {G : SurfaceGroup} {p q m : ℕ}
    {P : PeripheralSystem R.val (p + q)} {Q : PeripheralSystem G p} {B : BoundarySystem G q}
    (M : CoreMarking R G P Q B) (a : Fin m → PSLAxis R.val) (ha : IsSimpleCut R.val a)
    (V : SurfaceGroup) (hVG : Deck V = Deck G)
    (hK : Convex ℝ (klein '' CoreCover.coreDomain (Deck G))) :
    ∃ c : Fin m → PSLAxis V, IsSimpleCut V c ∧ ∀ i,
      range (c i).axis ⊆ _root_.interior (CoreCover.coreDomain (Deck G)) ∧
      ((c i).deck : PSL2) = (M.equivalence (a i).deck : PSL2) := by
  obtain ⟨hc,hf⟩ := faithful_discrete_representation_core M.representation
    M.representation_faithful M.representation_discrete
  rw [M.representation_range] at hc
  rw [M.represented_surface_eq] at hf
  let ρ : BorderedWP.MarkedRepresentation P (Fin.append (fun _ => 0) B.lengths) :=
    ⟨M.representation,M.mixedAdmissible hc hf⟩
  let U := BorderedWP.markedImage ρ
  have hu : U = G := M.represented_surface_eq
  have hv : U = V := by
    rw [hu]
    apply Subtype.ext
    apply congrArg SubgroupState.mk
    apply ClosedSubgroup.ext
    exact congrArg SetLike.coe hVG.symm
  let l := classicalLift (Deck R.val) R.val.property.2
  let l' := classicalLift (Deck U) U.property.2
  let _ : DiscreteTopology l.group := classicalLift_discrete (Deck R.val) R.val.property.2
  let _ : IsCancelSMul l.group ℍ := classicalLift_free (Deck R.val) R.val.property.2
  let _ : DiscreteTopology l'.group := classicalLift_discrete (Deck U) U.property.2
  let _ : IsCancelSMul l'.group ℍ := classicalLift_free (Deck U) U.property.2
  obtain ⟨b,hb,hword⟩ := actual_marked_simple_cut_of_original_reference ρ l l' a ha
  obtain ⟨c,hc,hc'⟩ := carry hv hb
  refine ⟨c,hc,fun i => ⟨?_,?_⟩⟩
  · rw [(hc' i).1,←hu]
    have hk : Convex ℝ (klein '' CoreCover.coreDomain (Deck U)) := by rw [hu]; exact hK
    exact original_marked_reference_cuff_in_actual_core_interior_of_peripheral
      P ρ l' hk (a i) (b i) (hword i)
  · rw [(hc' i).2,hword]
    rfl

end Trinion.Stock
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed
