import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingLocate

/-! Different incident lifts at a common wall give different shores downstairs. -/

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

namespace NeckCut

variable (K : NeckCut S r w)
local notation "Γ" => S.Source.val
variable (l : SL2Lift (Deck S.Source.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
local notation "κ" => prescribedNativeTuple Γ l K.axis
local notation "hκ" => prescribedNativeTuple_simple_disjoint Γ l K.axis K.simple
local notation "hf" => actual_reference_native_finite_area S.Source l
local notation "β" => peripheralCuspClassEquiv Γ l S.P
local notation "J" => MarkedCut.componentEquiv l.group κ (hκ).1 (hκ).2.1 (hκ).2.2 hf β
local notation "N" => CutTree.originalNativeCutDownstairsVertexEquiv Γ l K.axis

theorem edge_injective {i : Fin S.n} (P : Star S.g i (K.data l)) (e : Fin r) :
    Injective (fun t => (K.data l).edgeVertex (e,t)) := by
  intro a b h
  rcases Star.side_cases a (P.side e) with rfl|rfl <;>
    rcases Star.side_cases b (P.side e) with rfl|rfl
  · rfl
  · exact (P.outer e (h.symm.trans (P.near e))).elim
  · exact (P.outer e (h.trans (P.near e))).elim
  rfl

theorem no_loop {i : Fin S.n} (P : Star S.g i (K.data l)) (v : Vertex Γ K.axis)
    (e : Fin r) (d a : Deck Γ)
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
  rw [K.locate_orbit] at he'
  have hh := K.edge_injective l P e (he.trans he'.symm)
  subst s'
  obtain ⟨p,_,hp⟩ := native_chamber_side_iff_affine_sign Γ l K.axis K.simple e d g hg
  have h₁ := hp v z hz
  have h₂ := hp (a • v) t ht
  rw [← hs] at h₁
  rw [← hs'] at h₂
  by_contra hn
  apply positiveChamber_ne_of_common_wall Γ K.axis K.simple _ hn h' h
  exact by tauto

end NeckCut
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed
