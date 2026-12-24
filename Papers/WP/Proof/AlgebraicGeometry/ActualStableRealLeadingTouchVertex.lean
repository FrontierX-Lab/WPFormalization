import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingNoLoop

/-! The two based generators fix a chamber incident to every actual neck. -/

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

theorem incident_word (e : Fin r) (v : Vertex Γ K.axis) (z : Deck Γ)
    (h : pslConjugateOrInverse (K.axis e).deck z) (hv : z • v = v) :
    ∃ s, (K.data l).edgeVertex (e,s) = K.locate l v := by
  obtain ⟨d,hd⟩ := h
  have hw : (orderedLiftedWall Γ K.axis e d).val ⊆
      frontier (CutTree.componentRegion Γ K.axis v) := by
    apply original_cut_wall_incident_of_primitive_mem_chamber
    have hm := (mem_componentStabilizer_iff Γ K.axis v z).mpr hv
    rcases hd with h|h
    · exact h ▸ hm
    have hi : z⁻¹ = d * (K.axis e).deck * d⁻¹ := by rw [h]; group
    exact hi ▸ (CutTree.componentStabilizer Γ K.axis v).inv_mem hm
  obtain ⟨g,hg⟩ := exists_original_native_axisLift_eq_ordered Γ l K.axis e d
  obtain ⟨t,ht⟩ := componentRegion_nonempty Γ K.axis v
  obtain ⟨s,hs⟩ := finTwoEquiv.surjective (cutLiftSide l.group t (κ e) g)
  exact ⟨s,K.locate_wall l e d g hg v t ht hw s hs.symm⟩

theorem incident_both (v : Vertex Γ K.axis) (ha : K.a • v = v) (hb : K.b • v = v)
    (e : Fin r) : ∃ s, (K.data l).edgeVertex (e,s) = K.locate l v := by
  have h := (@pslConjugateOrInverse_equivalence Γ).symm (K.neck e)
  apply K.incident_word l e v _ h
  split
  · exact hb
  rw [mul_smul,ha,hb]

end NeckCut

namespace Trinion
local notation "Γ" => S.Source.val
open FreeGroup (of)

variable {K : NeckCut S r w}

structure Chamber (K : NeckCut S r w) where
  v : Vertex Γ K.axis
  basis : FreeGroup Bool ≃* CutTree.componentStabilizer Γ K.axis v
  root : (basis (of true)).val = K.a
  other : (basis (of false)).val = K.b

namespace Chamber

variable (P : Chamber K)

theorem fixed_a : K.a • P.v = P.v := by
  rw [← P.root]
  exact (mem_componentStabilizer_iff Γ K.axis P.v _).mp (P.basis _).property

theorem fixed_b : K.b • P.v = P.v := by
  rw [← P.other]
  exact (mem_componentStabilizer_iff Γ K.axis P.v _).mp (P.basis _).property

end Chamber
end Trinion
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed
