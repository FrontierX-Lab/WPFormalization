import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingStarRecursion

/-! Read the marked descriptor at a lifted chamber. -/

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

def locate (v : Vertex Γ K.axis) : Fin (K.data l).components :=
  (J) ((N).symm (downstairsComponent Γ K.axis v))

theorem locate_orbit (g : Deck Γ) (v : Vertex Γ K.axis) :
    K.locate l (g • v) = K.locate l v := by
  have h : downstairsComponent Γ K.axis (g • v) = downstairsComponent Γ K.axis v :=
    ((Classical.downstairs_component_orbit Γ K.axis K.simple v (g • v)).mpr ⟨g,rfl⟩).symm
  rw [locate,locate,h]

theorem locate_peripheral (i : Fin S.n) (v : Vertex Γ K.axis) (e : Deck Γ)
    (h : pslConjugateOrInverse (S.P.generator i) e) (hv : e • v = v) :
    K.locate l v = (K.data l).cuspVertex i := by
  let p := peripheralPrimitive Γ l S.P i
  have hp : l.equivalence p.val = S.P.generator i := l.equivalence.apply_symm_apply _
  have hu := original_native_cusp_vertex_of_signed_fixed_word Γ l K.axis K.simple p v e
    (hp.symm ▸ h) hv
  rw [locate,← hu,(N).symm_apply_apply]
  rfl

theorem locate_wall (e : Fin r) (d : Deck Γ) (g : l.group)
    (hg : axisLift l.group (κ e) g = (orderedLiftedWall Γ K.axis e d).val)
    (v : Vertex Γ K.axis) (z : ℍ) (hz : z ∈ CutTree.componentRegion Γ K.axis v)
    (h : (orderedLiftedWall Γ K.axis e d).val ⊆ frontier (CutTree.componentRegion Γ K.axis v))
    (s : Fin 2) (hs : cutLiftSide l.group z (κ e) g = finTwoEquiv s) :
    (K.data l).edgeVertex (e,s) = K.locate l v := by
  change (J) (sideVertex l.group κ (hκ).1 (hκ).2.1 (hκ).2.2 (e,s)) = _
  rw [original_sideVertex_eq_factoryVertex_of_ordered Γ l K.axis K.simple e d g hg v z hz h s hs,
    locate,← originalNativeCutDownstairsVertexEquiv_factoryVertex Γ l K.axis v z hz,
    (N).symm_apply_apply]

end NeckCut
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed
