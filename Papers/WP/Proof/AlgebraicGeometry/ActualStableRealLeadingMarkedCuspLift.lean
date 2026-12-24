import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingMarkedCuspSide
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingNoLoop

/-! Axis conjugacy in the root trinion can be tested within its stabilizer. -/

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
variable {S : Fixed} (l : SL2Lift (Deck S.Source.val))
  [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
  (K : Full S)
namespace Full
open Trinion WP.V5.Local.Statements

local notation "Γ" => S.Source.val
local notation "κ" => prescribedNativeTuple S.Source.val l K.axis
local notation "hκ" => prescribedNativeTuple_simple_disjoint S.Source.val l K.axis K.simple
local notation "hf" => actual_reference_native_finite_area S.Source l
local notation "β" => peripheralCuspClassEquiv Γ l S.P

theorem locate_orbit (g : Deck Γ) (v : Vertex Γ K.axis) :
    K.locate l (g • v) = K.locate l v := by
  have h : downstairsComponent Γ K.axis (g • v) = downstairsComponent Γ K.axis v :=
    ((Classical.downstairs_component_orbit Γ K.axis K.simple v (g • v)).mpr ⟨g,rfl⟩).symm
  rw [locate,locate,h]

theorem cusp_unique {i : Fin S.n} (hr : 1 < pantsDimension S.g S.n ∨ 1 < S.n) (v : Vertex Γ K.axis)
    (hv : K.locate l v = (K.data l).cuspVertex i)
    (e : Fin (pantsDimension S.g S.n)) (d a : Deck Γ)
    (h : (orderedLiftedWall Γ K.axis e d).val ⊆ frontier (CutTree.componentRegion Γ K.axis v))
    (h' : (orderedLiftedWall Γ K.axis e d).val ⊆
      frontier (CutTree.componentRegion Γ K.axis (a • v))) : a • v = v := by
  obtain ⟨g,hg⟩ := exists_original_native_axisLift_eq_ordered Γ l K.axis e d
  obtain ⟨z,hz⟩ := componentRegion_nonempty Γ K.axis v
  obtain ⟨t,ht⟩ := componentRegion_nonempty Γ K.axis (a • v)
  obtain ⟨s,hs⟩ := finTwoEquiv.surjective (cutLiftSide l.group z (κ e) g)
  obtain ⟨s',hs'⟩ := finTwoEquiv.surjective (cutLiftSide l.group t (κ e) g)
  have he := K.locate_wall l e d g hg v z hz h s hs.symm
  have he' := K.locate_wall l e d g hg (a • v) t ht h' s' hs'.symm
  rw [K.locate_orbit l] at he'
  have hc : (K.data l).ConnectedWithin Finset.univ :=
    cut_connected l.group κ (hκ).1 (hκ).2.1 (hκ).2.2 hf β
  have hh := cusp_side (K.data l) hc i (K.trivalent l _).2 hr e (he.trans hv) (he'.trans hv)
  subst s'
  obtain ⟨p,_,hp⟩ := native_chamber_side_iff_affine_sign Γ l K.axis K.simple e d g hg
  have h₁ := hp v z hz
  have h₂ := hp (a • v) t ht
  rw [← hs] at h₁
  rw [← hs'] at h₂
  by_contra hn
  apply positiveChamber_ne_of_common_wall Γ K.axis K.simple _ hn h' h
  exact by tauto

theorem axial_unique {i : Fin S.n} (hr : 1 < pantsDimension S.g S.n ∨ 1 < S.n) (v : Vertex Γ K.axis)
    (hv : K.locate l v = (K.data l).cuspVertex i)
    {z : Deck Γ} (e : Fin (pantsDimension S.g S.n))
    (h : pslConjugateOrInverse (K.axis e).deck z)
    (hz : z • v = v) : ∀ g : Deck Γ, z • (g • v) = g • v → g • v = v := by
  obtain ⟨d,hd⟩ := h
  have hl (u : Vertex Γ K.axis) (hu : z • u = u) :
      (orderedLiftedWall Γ K.axis e d).val ⊆ frontier (CutTree.componentRegion Γ K.axis u) := by
    apply original_cut_wall_incident_of_primitive_mem_chamber
    have hm := (mem_componentStabilizer_iff Γ K.axis u z).mpr hu
    rcases hd with h|h
    · exact h ▸ hm
    have hh : z⁻¹ = d * (K.axis e).deck * d⁻¹ := by rw [h]; group
    exact hh ▸ (CutTree.componentStabilizer Γ K.axis u).inv_mem hm
  exact fun g hg => K.cusp_unique l hr v hv e d g (hl _ hz) (hl _ hg)

end Full
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed
