import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingMarkedAnchoredCusp
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingMeridianSign

/-! Within a marked trinion, the meridian changes parity of degree. -/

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

open WP.V5.Local.Statements
namespace Full

variable (K : Full S)
local notation "Γ" => S.Source.val

open Trinion
variable {w₀ : Vertex S.Source.val K.axis}
    (B : FreeGroup Bool ≃* CutTree.componentStabilizer S.Source.val K.axis w₀)

theorem reflect_degree {u v : FreeGroup Bool}
    (h : IsConj (B u).val (B v).val)
    (hu : ∀ g : Deck Γ, (B u).val • (g • w₀) = g • w₀ → g • w₀ = w₀) :
    (Trinion.degree u).toAdd = (Trinion.degree v).toAdd := by
  suffices IsConj u v by rw [degree_conj this]
  obtain ⟨g,hg⟩ := isConj_iff.mp h
  have hv : (B v).val • w₀ = w₀ :=
    (mem_componentStabilizer_iff Γ K.axis w₀ _).mp (B v).property
  have he : (B u).val • (g⁻¹ • w₀) = g⁻¹ • w₀ := by
    rw [← mul_smul,show (B u).val * g⁻¹ = g⁻¹ * (B v).val from by rw [← hg]; group,
      mul_smul,hv]
  have hm := (mem_componentStabilizer_iff Γ K.axis w₀ _).mpr (hu _ he)
  let e : CutTree.componentStabilizer Γ K.axis w₀ := ⟨g,by
    have h' := (CutTree.componentStabilizer Γ K.axis w₀).inv_mem hm
    rwa [inv_inv] at h'⟩
  refine isConj_iff.mpr ⟨B.symm e,B.injective ?_⟩
  rw [map_mul,map_mul,map_inv,B.apply_symm_apply]
  exact Subtype.ext hg

theorem signed_degree {u v : FreeGroup Bool}
    (h : pslConjugateOrInverse (B u).val (B v).val)
    (hu : ∀ g : Deck Γ, (B u).val • (g • w₀) = g • w₀ → g • w₀ = w₀) :
    (Trinion.degree u).toAdd = (Trinion.degree v).toAdd ∨
      (Trinion.degree u).toAdd = -(Trinion.degree v).toAdd := by
  obtain ⟨d,hd|hd⟩ := h
  · exact Or.inl (K.reflect_degree B (isConj_iff.mpr ⟨d,hd.symm⟩) hu)
  right
  have hh : IsConj (B u).val (B v⁻¹).val := by
    refine isConj_iff.mpr ⟨d,?_⟩
    rw [map_inv,Subgroup.coe_inv,hd]
    group
  have he := K.reflect_degree B hh hu
  rw [map_inv] at he
  exact he

theorem parity {u v : FreeGroup Bool}
    (h : pslConjugateOrInverse (B (FreeGroup.of true)).val (B u).val)
    (hu : ∀ g : Deck Γ, (B (FreeGroup.of true)).val • (g • w₀) = g • w₀ → g • w₀ = w₀)
    (h' : pslConjugateOrInverse (B v).val (B (v * u)).val)
    (hv : ∀ g : Deck Γ, (B v).val • (g • w₀) = g • w₀ → g • w₀ = w₀) : False := by
  have h₁ := K.signed_degree B h hu
  have h₂ := K.signed_degree B h' hv
  have hu' : (Trinion.degree (FreeGroup.of true)).toAdd = 1 := by simp [Trinion.degree]
  rw [hu'] at h₁
  rw [map_mul] at h₂
  change (Trinion.degree v).toAdd = (Trinion.degree v).toAdd + (Trinion.degree u).toAdd ∨
    (Trinion.degree v).toAdd = -((Trinion.degree v).toAdd + (Trinion.degree u).toAdd) at h₂
  omega

end Full
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed
