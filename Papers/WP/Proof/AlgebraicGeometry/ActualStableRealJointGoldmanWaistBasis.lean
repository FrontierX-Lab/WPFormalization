import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanTrinion

/-! Align both cusp generators with the actual oriented wall of their chamber. -/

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

def backVertex {v w : Vertex Γ K.axis} (d : Deck Γ) (hd : d • v = w) :
    CutTree.componentStabilizer Γ K.axis w ≃* CutTree.componentStabilizer Γ K.axis v where
  toFun b := ⟨d⁻¹ * b.val * d, by
    have he : b.val • w = w := b.property
    change (d⁻¹ * b.val * d) • v = v
    rw [mul_smul, hd, mul_smul, he, ← hd, inv_smul_smul]⟩
  invFun b := ⟨d * b.val * d⁻¹, by
    have he : b.val • v = v := b.property
    change (d * b.val * d⁻¹) • w = w
    rw [← hd, mul_smul, inv_smul_smul, mul_smul, he]⟩
  left_inv b := Subtype.ext (by
    change d * (d⁻¹ * b.val * d) * d⁻¹ = b.val
    group)
  right_inv b := Subtype.ext (by
    change d⁻¹ * (d * b.val * d⁻¹) * d = b.val
    group)
  map_mul' b c := Subtype.ext (by
    change d⁻¹ * (b.val * c.val) * d = d⁻¹ * b.val * d * (d⁻¹ * c.val * d)
    group)

include l in
theorem aligned_waist (v : Vertex Γ K.axis) (hn : 1 < S.n)
    (q : Fin (pantsDimension S.g S.n) × Fin 2)
    (hq : (K.data l).edgeVertex q = K.locate l v)
    (hu : ∀ t, (K.data l).edgeVertex t = K.locate l v → t = q)
    (hv : (K.axis q.1).deck ∈ CutTree.componentStabilizer Γ K.axis v) :
    ∃ B : FreeGroup Bool ≃* CutTree.componentStabilizer Γ K.axis v,
      ((B (of false)).val = (K.axis q.1).deck ∨
        (B (of false)).val = (K.axis q.1).deck⁻¹) ∧
      Peripheral S.P (B (of true)).val ∧ Peripheral S.P (B (of false * of true)).val := by
  let c := K.locate l v
  let w := Full.anchor l K c
  let b := (K.axis q.1).deck
  obtain ⟨A, ⟨t, ht⟩, hx, hy⟩ := anchored_waist l K c q hq hu
  obtain ⟨i, hi⟩ := hx
  have hi' := K.locate_peripheral l i w _ hi (A (of true)).property
  rw [Full.anchor_label] at hi'
  obtain ⟨d, hd⟩ := Full.anchor_orbit l K c v rfl
  have hfix : b • (t⁻¹ • w) = t⁻¹ • w := by
    have he : (A (of false)).val • w = w := (A (of false)).property
    rcases ht with h | h
    · rw [h, mul_smul, mul_smul] at he
      exact eq_inv_smul_iff.mpr he
    rw [h, mul_smul, mul_smul] at he
    exact (inv_smul_eq_iff.mp (eq_inv_smul_iff.mpr he)).symm
  have he : t • v = w := by
    change d • v = w at hd
    rw [← hd, ← mul_smul t⁻¹ d] at hfix
    have hx' := K.axial_unique l (Or.inr hn) v hi' q.1
      ((@pslConjugateOrInverse_equivalence Γ).refl b) hv (t⁻¹ * d) hfix
    rw [mul_smul, hd] at hx'
    exact (inv_smul_eq_iff.mp hx').symm
  let e := backVertex K t he
  have hc (x : CutTree.componentStabilizer Γ K.axis w) (h : Peripheral S.P x.val) :
      Peripheral S.P (e x).val := by
    obtain ⟨j, hj⟩ := h
    exact ⟨j, (@pslConjugateOrInverse_equivalence Γ).trans hj ⟨t⁻¹, Or.inl (by
      rw [inv_inv]
      rfl)⟩⟩
  refine ⟨A.trans e, ?_, hc _ ⟨i, hi⟩, hc _ hy⟩
  change t⁻¹ * (A (of false)).val * t = b ∨ t⁻¹ * (A (of false)).val * t = b⁻¹
  rcases ht with h | h
  · left
    rw [h]
    unfold b
    group
  right
  rw [h]
  unfold b
  group

end Full
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed
