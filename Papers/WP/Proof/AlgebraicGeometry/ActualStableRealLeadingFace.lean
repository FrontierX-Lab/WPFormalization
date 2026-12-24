import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingMeridianSign

/-! On a pants vertex without self-edges, boundary conjugacies lift inside the vertex group. -/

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


namespace Trinion

open FreeGroup (of)

local notation "Γ" => S.Source.val
variable {K : NeckCut S r w}

structure Face (K : NeckCut S r w) where
  v : Vertex S.Source.val K.axis
  basis : FreeGroup Bool ≃* CutTree.componentStabilizer S.Source.val K.axis v
  root : (basis (of true)).val = K.a
  other : (basis (of false)).val = K.b
  noLoop : ∀ (i : Fin r) (d g : Deck S.Source.val),
    (orderedLiftedWall S.Source.val K.axis i d).val ⊆
      frontier (CutTree.componentRegion S.Source.val K.axis v) →
    (orderedLiftedWall S.Source.val K.axis i d).val ⊆
      frontier (CutTree.componentRegion S.Source.val K.axis (g • v)) → g • v = v

namespace Face

variable (P : Face K)

def unique (z : Deck Γ) : Prop := ∀ g : Deck Γ, z • (g • P.v) = g • P.v → g • P.v = P.v

theorem parabolic (z : Deck Γ) (hp : IsParabolicPSL (z : PSL2))
    (hv : z • P.v = P.v) : P.unique z := by
  obtain ⟨_,_,h⟩ := parabolic_fixes_unique_native_component Γ K.axis K.simple z hp
  exact fun g hg => (h _ hg).trans (h _ hv).symm

theorem axial {z : Deck Γ} (i : Fin r) (h : pslConjugateOrInverse (K.axis i).deck z)
    (hv : z • P.v = P.v) : P.unique z := by
  obtain ⟨d,hd⟩ := h
  have hl (u : Vertex Γ K.axis) (hu : z • u = u) :
      (orderedLiftedWall Γ K.axis i d).val ⊆ frontier (CutTree.componentRegion Γ K.axis u) := by
    apply original_cut_wall_incident_of_primitive_mem_chamber
    have hm := (mem_componentStabilizer_iff Γ K.axis u z).mpr hu
    rcases hd with h|h
    · exact h ▸ hm
    have hi : z⁻¹ = d * (K.axis i).deck * d⁻¹ := by rw [h]; group
    exact hi ▸ (CutTree.componentStabilizer Γ K.axis u).inv_mem hm
  exact fun g hg => P.noLoop i d g (hl _ hv) (hl _ hg)

theorem reflect {u v : FreeGroup Bool} (h : IsConj (P.basis u).val (P.basis v).val)
    (hu : P.unique (P.basis u).val) : IsConj u v := by
  obtain ⟨g,hg⟩ := isConj_iff.mp h
  have hv : (P.basis v).val • P.v = P.v :=
    (mem_componentStabilizer_iff Γ K.axis P.v _).mp (P.basis v).property
  have he : (P.basis u).val • (g⁻¹ • P.v) = g⁻¹ • P.v := by
    rw [← mul_smul,show (P.basis u).val * g⁻¹ = g⁻¹ * (P.basis v).val from by rw [← hg]; group,
      mul_smul,hv]
  have hm := (mem_componentStabilizer_iff Γ K.axis P.v _).mpr (hu _ he)
  let e : CutTree.componentStabilizer Γ K.axis P.v := ⟨g,by
    have h' := (CutTree.componentStabilizer Γ K.axis P.v).inv_mem hm
    rwa [inv_inv] at h'⟩
  refine isConj_iff.mpr ⟨P.basis.symm e,P.basis.injective ?_⟩
  rw [map_mul,map_mul,map_inv,P.basis.apply_symm_apply]
  exact Subtype.ext hg

end Face
end Trinion

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed
