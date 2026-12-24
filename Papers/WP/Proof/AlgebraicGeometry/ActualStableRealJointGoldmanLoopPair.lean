import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanAnchoredLoop

/-! Transport the two signed generators to any chosen lift of the cut torus. -/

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
open FreeGroup (of)
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Holonomy.Goldman.Periods

open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Holonomy.Goldman

theorem loop_contact {n r : ℕ} (D : MulticurveCutData n r) (hr : r = 1)
    (c : Fin D.components) (hc : D.boundaryCount c = 3) : ∃ i, D.cuspVertex i = c := by
  by_contra! hn
  let _ : IsEmpty {i // D.cuspVertex i = c} := ⟨fun i => hn i.val i.property⟩
  have hk := Fintype.card_le_of_injective
    (fun b : {j // D.edgeVertex j = c} => b.val) Subtype.val_injective
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hk
  change Fintype.card ({i // D.cuspVertex i = c} ⊕ {j // D.edgeVertex j = c}) = 3 at hc
  rw [Fintype.card_sum, Fintype.card_eq_zero] at hc
  omega

theorem loop_pair (v : Vertex Γ K.axis)
    (e : Fin (pantsDimension S.g S.n)) (hn : S.n = 1)
    (hw : pantsDimension S.g S.n = 1) :
    ∃ u w : CutTree.componentStabilizer Γ K.axis v,
      freePair u w ∧ Peripheral S.P (u.val⁻¹ * w.val) ∧
      IsConj (K.axis e).deck u.val ∧ IsConj (K.axis e).deck w.val := by
  let μ := classicalLift (Deck Γ) S.Source.val.property.2
  let _ : DiscreteTopology μ.group := classicalLift_discrete (Deck Γ) S.Source.val.property.2
  let _ : IsCancelSMul μ.group ℍ := classicalLift_free (Deck Γ) S.Source.val.property.2
  let c := K.locate μ v
  obtain ⟨i, hi⟩ := loop_contact (K.data μ) hw c (K.trivalent μ c).2
  obtain ⟨B, hp, hb, ht⟩ := anchored_loop μ K c i e hn hw hi
  obtain ⟨d, hd⟩ := Full.anchor_orbit μ K c v rfl
  let E := backVertex K d hd
  have he (x : CutTree.componentStabilizer Γ K.axis (Full.anchor μ K c)) :
      pslConjugateOrInverse x.val (E x).val := ⟨d⁻¹, Or.inl (by rw [inv_inv]; rfl)⟩
  have eq := @pslConjugateOrInverse_equivalence Γ
  obtain ⟨j, hj⟩ := hp
  exact oriented_basis _ (B.trans E) ⟨j, eq.trans hj (he _)⟩
    (eq.trans hb (he _)) (eq.trans ht (he _))

theorem wall_dichotomy (e : Fin (pantsDimension S.g S.n)) {v w t : Vertex Γ K.axis}
    (hv : (K.axis e).deck • v = v) (hw : (K.axis e).deck • w = w)
    (ht : (K.axis e).deck • t = t) (hne : v ≠ w) : t = v ∨ t = w := by
  let W := orderedLiftedWall Γ K.axis e 1
  have hi {u : Vertex Γ K.axis} (hu : (K.axis e).deck • u = u) :
      W.val ⊆ frontier (CutTree.componentRegion Γ K.axis u) := by
    apply original_cut_wall_incident_of_primitive_mem_chamber
    simpa only [one_mul, inv_one, mul_one] using
      (mem_componentStabilizer_iff Γ K.axis u _).mpr hu
  by_contra! h
  have h₁ := positiveChamber_ne_of_common_wall Γ K.axis K.simple W hne (hi hv) (hi hw)
  have h₂ := positiveChamber_ne_of_common_wall Γ K.axis K.simple W h.1 (hi ht) (hi hv)
  have h₃ := positiveChamber_ne_of_common_wall Γ K.axis K.simple W h.2 (hi ht) (hi hw)
  tauto

end Full
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed
