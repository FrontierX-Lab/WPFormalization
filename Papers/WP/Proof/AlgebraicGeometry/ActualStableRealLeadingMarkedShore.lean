import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingReverseAxis

/-! Rebase both meridians at the actual selected lift of each incident neck. -/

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

open WP.Geometry.HyperbolicBoundary WP.Geometry.HyperbolicModel.Axial

open FreeGroup (of)

open WP.V5.Local.BorderedWP.TraceCoordinates WP.V5.Spectral.Classical

local notation "Γ" => S.Source.val
variable {K : NeckCut S r w} {D : MulticurveCutData S.n r} {i : Fin S.n}

structure MarkedAt (K : NeckCut S r w) (e : Fin r) where
  v : Vertex Γ K.axis
  z : ℍ
  inside : z ∈ CutTree.componentRegion Γ K.axis v
  touches : axisWall (K.axis e) ⊆ frontier (CutTree.componentRegion Γ K.axis v)
  x : CutTree.componentStabilizer Γ K.axis v
  y : CutTree.componentStabilizer Γ K.axis v
  names : label x.val y.val = w

theorem wall_one (K : NeckCut S r w) (e : Fin r) :
    (orderedLiftedWall Γ K.axis e 1).val = axisWall (K.axis e) := by
  change (fun z : ℍ => (1 : PSL2) • z) '' range (K.axis e).axis = _
  simp [axisWall]

theorem Based.marked (h : Based K) (e : Fin r) : Nonempty (MarkedAt K e) := by
  obtain ⟨v,ha,hb⟩ := h
  let p := if 1 < r ∧ e.val = 0 then K.b else K.b * K.a
  have hp : p • v = v := by
    dsimp [p]
    split
    · exact hb
    rw [mul_smul,ha,hb]
  obtain ⟨d,hd⟩ := K.neck e
  have hm (g : Deck Γ) (hg : g • v = v) :
      d * g * d⁻¹ ∈ CutTree.componentStabilizer Γ K.axis (d • v) := by
    apply (mem_componentStabilizer_iff Γ K.axis _ _).mpr
    change (d * g * d⁻¹) • (d • v) = d • v
    rw [mul_smul,inv_smul_smul,mul_smul,hg]
  have hK : (K.axis e).deck ∈ CutTree.componentStabilizer Γ K.axis (d • v) := by
    rcases hd with h|h
    · rw [h]
      exact hm _ hp
    rw [h]
    exact hm p⁻¹ (inv_smul_eq_iff.mpr hp.symm)
  obtain ⟨z,hz⟩ := componentRegion_nonempty Γ K.axis (d • v)
  refine ⟨⟨d • v,z,hz,?_,⟨_,hm _ ha⟩,⟨_,hm _ hb⟩,
    (label_eq.mpr ⟨d,rfl,rfl⟩).symm.trans K.names⟩⟩
  rw [← wall_one]
  apply original_cut_wall_incident_of_primitive_mem_chamber
  simpa using hK

end Trinion
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed
