import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointPhysicalSingleChambers

/-! The two local sides exhaust the lift of the only waist. -/

noncomputable section
set_option autoImplicit false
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

namespace Trinion.Single

open FreeGroup (of)

local notation "Γ" => Subtype.val (Fixed.Source S)
variable {K : NeckCut S 1 w}

open WP.V5.Local.BasedCarrier
variable {w' : S.Words} {K' : NeckCut S r w'}

open WP.Geometry.HyperbolicGaps.Normal OrderTrace
open WP.V5.Local.Statements



variable {v : Vertex S.Source.val K.axis}
    (B : FreeGroup Bool ≃* CutTree.componentStabilizer S.Source.val K.axis v)


theorem axial_pair {z : Deck Γ} (h : pslConjugateOrInverse (K.axis 0).deck z)
    {p q r : Vertex Γ K.axis} (hp : z • p = p) (hq : z • q = q) (hr : z • r = r)
    (hne : p ≠ q) : r = p ∨ r = q := by
  obtain ⟨d,hd⟩ := h
  let W := orderedLiftedWall Γ K.axis 0 d
  have hi {u : Vertex Γ K.axis} (hu : z • u = u) :
      W.val ⊆ frontier (CutTree.componentRegion Γ K.axis u) := by
    apply original_cut_wall_incident_of_primitive_mem_chamber
    have hm := (mem_componentStabilizer_iff Γ K.axis u z).mpr hu
    rcases hd with h'|h'
    · exact h' ▸ hm
    have hh : z⁻¹ = d * (K.axis 0).deck * d⁻¹ := by rw [h']; group
    exact hh ▸ (CutTree.componentStabilizer Γ K.axis u).inv_mem hm
  by_contra! hn
  have h₁ := positiveChamber_ne_of_common_wall Γ K.axis K.simple W hne (hi hp) (hi hq)
  have h₂ := positiveChamber_ne_of_common_wall Γ K.axis K.simple W hn.1 (hi hr) (hi hp)
  have h₃ := positiveChamber_ne_of_common_wall Γ K.axis K.simple W hn.2 (hi hr) (hi hq)
  tauto

def signClass (u t : FreeGroup Bool) := IsConj u t ∨ IsConj u⁻¹ t

theorem signDegree {u t : FreeGroup Bool} (h : signClass u t) :
    (Trinion.degree t).toAdd = (Trinion.degree u).toAdd ∨
      (Trinion.degree t).toAdd = -(Trinion.degree u).toAdd := by
  rcases h with h|h
  · exact Or.inl (congrArg _ (degree_conj h).symm)
  right
  rw [← degree_conj h,map_inv]
  rfl

theorem signWitness {u t : FreeGroup Bool} (d : Deck Γ) (hd : d • v = v)
    (h : (B t).val = d * (B u).val * d⁻¹ ∨ (B t).val = d * (B u).val⁻¹ * d⁻¹) :
    signClass u t := by
  let e := B.symm ⟨d,(mem_componentStabilizer_iff _ _ _ _).mpr hd⟩
  rcases h with h|h
  · left
    refine isConj_iff.mpr ⟨e,B.injective ?_⟩
    rw [map_mul,map_mul,map_inv,show B e = _ from B.apply_symm_apply _]
    exact Subtype.ext h.symm
  right
  refine isConj_iff.mpr ⟨e,B.injective ?_⟩
  rw [map_mul,map_mul,map_inv,map_inv,show B e = _ from B.apply_symm_apply _]
  exact Subtype.ext h.symm

theorem incident_at {u t : FreeGroup Bool} (d : Deck Γ)
    (h : (B t).val = d * (B u).val * d⁻¹ ∨ (B t).val = d * (B u).val⁻¹ * d⁻¹) :
    (B u).val • (d⁻¹ • v) = d⁻¹ • v := by
  have ht : (B t).val • v = v := (mem_componentStabilizer_iff _ _ _ _).mp (B t).property
  rcases h with h|h
  · rw [h,mul_smul,mul_smul] at ht
    exact (eq_inv_smul_iff.mpr ht)
  rw [h,mul_smul,mul_smul] at ht
  exact (inv_smul_eq_iff.mp (eq_inv_smul_iff.mpr ht)).symm


end Trinion.Single
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed
