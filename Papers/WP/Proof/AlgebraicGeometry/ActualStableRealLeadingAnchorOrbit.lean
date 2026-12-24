import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingSimpleRecursion

/-! Anchor a gap at the chamber used in any chosen stock marking. -/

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
variable {S : Fixed} {w : S.Words} (l : SL2Lift (Deck S.Source.val))
  [DiscreteTopology l.group] [IsCancelSMul l.group ℍ] {r : ℕ}
  (K : NeckCut S r w)
namespace Trinion

local notation "Γ" => S.Source.val
local notation "κ" => prescribedNativeTuple S.Source.val l K.axis
local notation "hκ" => prescribedNativeTuple_simple_disjoint S.Source.val l K.axis K.simple
local notation "hi" => (hκ).1
local notation "hs" => (hκ).2.1
local notation "hd" => (hκ).2.2
local notation "hf" => actual_reference_native_finite_area S.Source l
local notation "a" => nativeReferencePSLAxis Γ l ∘ κ
local notation "hsimple" => nativeReferencePSLAxes_simple Γ l κ hs hd
local notation "β" => peripheralCuspClassEquiv Γ l S.P
local notation "Q" => cutData l.group κ hi hs hd hf β
local notation "F" => orderedCut l.group κ
local notation "z" c:max => FiniteCut.GlobalFactory.lift l.group F
  ((componentEquiv l.group κ hi hs hd hf β).symm c)
local notation "G" c:max => cutSurface Γ l F (z c)
local notation "m₀" c:max => orderedNativeMixedLift S.Source l κ hi hs hd hf β c
local notation "Ω" c:max => FiniteCut.pieceGroup l.group F (z c)
local notation "hSub" c:max =>
  original_finite_cut_deck_inclusion S.Source l F (z c) (G c) (m₀ c) rfl

theorem anchor_label (c : Fin (Q).components) : K.locate l (anchor l K c) = c := by
  let J := componentEquiv l.group κ hi hs hd hf β
  let v := anchor l K c
  let N := originalNativeCutDownstairsVertexEquiv Γ l K.axis
  have hu := lift_mem l.group F (J.symm c)
  have hv : z c ∈ CutTree.componentRegion Γ K.axis v := ⟨_,rfl⟩
  have hN : N (factoryVertex l.group F (z c) hu) = downstairsComponent Γ K.axis v :=
    originalNativeCutDownstairsVertexEquiv_factoryVertex Γ l K.axis v (z c) hv
  have hJ : factoryVertex l.group F (z c) hu = J.symm c := by
    apply (componentImage_iff l.group F (J.symm c) _).mp
    exact ⟨z c,FiniteCut.mem_cutComponent l.group F _ hu,rfl⟩
  change J (N.symm (downstairsComponent Γ K.axis v)) = c
  rw [← hN,N.symm_apply_apply,hJ,J.apply_symm_apply]

theorem anchor_orbit (c : Fin (Q).components) (v : Vertex Γ K.axis) (hv : K.locate l v = c) :
    ∃ d : Deck Γ, d • v = anchor l K c := by
  apply (Classical.downstairs_component_orbit Γ K.axis K.simple v (anchor l K c)).mp
  exact (originalNativeCutDownstairsVertexEquiv Γ l K.axis).symm.injective
    ((componentEquiv l.group κ hi hs hd hf β).injective
      (hv.trans (anchor_label l K c).symm))

theorem anchor_based (i : Fin S.n) (h : Based K)
    (hp : pslConjugateOrInverse (S.P.generator i) K.a) :
    let v := anchor l K ((Q).cuspVertex i)
    ∃ x y : CutTree.componentStabilizer Γ K.axis v, label x.val y.val = w := by
  intro v
  obtain ⟨c,ha,hb⟩ := h
  obtain ⟨d,hdeck⟩ := anchor_orbit l K _ _ (K.locate_peripheral l i c K.a hp ha)
  have hm (e : Deck Γ) (he : e • c = c) : d * e * d⁻¹ ∈ CutTree.componentStabilizer Γ K.axis v := by
    apply (mem_componentStabilizer_iff Γ K.axis v _).mpr
    change d • c = v at hdeck
    change (d * e * d⁻¹) • v = v
    rw [← hdeck,mul_smul,inv_smul_smul,mul_smul,he]
  exact ⟨⟨_,hm K.a ha⟩,⟨_,hm K.b hb⟩,(label_eq.mpr ⟨d,rfl,rfl⟩).symm.trans K.names⟩

end Trinion
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed
