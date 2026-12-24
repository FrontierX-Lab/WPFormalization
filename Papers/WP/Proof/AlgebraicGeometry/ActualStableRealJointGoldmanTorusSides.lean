import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanLoopPair

/-! The opposite chamber of an oriented torus pair supplies a genuine stable letter. -/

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

open scoped Pointwise

theorem physical_region {R : SurfaceGroup} (a : Fin 1 → PSLAxis R)
    (s : FN.CutComponent (a 0)) : ∃ v : Vertex R a,
      CutTree.componentRegion R a v = FN.componentRegion (a 0) s := by
  have h : CutTree.cutOpen R a = FN.cutComplement (a 0) :=
    (congrArg (CutTree.cutOpen R) (show a = (fun _ : Fin 1 => a 0) from
      funext fun i => congrArg a (Subsingleton.elim i 0))).trans
        (singleton_physical_cutOpen R _)
  let e : FN.CutPoint (a 0) ≃ₜ CutTree.CutPoint R a := Homeomorph.setCongr h.symm
  let f := e.continuous.connectedComponentsMap
  have hf : Injective f := by
    intro c d he
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe d
    exact congrArg e.symm.continuous.connectedComponentsMap he
  have he : CutTree.componentRegion R a (f s) = FN.componentRegion (a 0) s := by
    ext x
    constructor
    · rintro ⟨hp, hx⟩
      refine ⟨e.symm ⟨x, hp⟩, hf ?_, rfl⟩
      exact (congrArg ConnectedComponents.mk (e.apply_symm_apply ⟨x, hp⟩)).trans hx
    rintro ⟨p, hp, rfl⟩
    exact ⟨(e p).property, congrArg f hp⟩
  exact ⟨f s, he⟩

theorem side_ne {R : SurfaceGroup} {a : PSLAxis R} (S : CutSides a) :
    FN.componentRegion a S.left ≠ FN.componentRegion a S.right := by
  intro h
  obtain ⟨p, hp⟩ := ConnectedComponents.surjective_coe S.left
  have hx : p.val ∈ FN.componentRegion a S.left := ⟨p, hp, rfl⟩
  obtain ⟨x, hx', ex⟩ := S.leftSide hx
  obtain ⟨y, hy', ey⟩ := S.rightSide (h ▸ hx)
  have he := (isometry_smul ℍ S.normalization).injective (ex.trans ey.symm)
  subst y
  exact (not_lt_of_ge (show 0 < x.re from hy').le) hx'

abbrev puncturedTorus : Fixed := ⟨1, 1, by decide, 0, fun _ => le_rfl⟩

variable (E : Full puncturedTorus)
local notation "A" => E.axis (0 : Fin 1)
local notation "D" => E.P.sides (0 : Fin 1)
local notation "Δ" => puncturedTorus.Source.val
local notation "U" => FN.componentRegion (A) (D).left
local notation "W" => FN.componentRegion (A) (D).right

theorem torus_sides (d : Deck Δ) (h : (A).deck • (d • U) = d • U) :
    d • U = U ∨ d • U = W := by
  obtain ⟨v, hv⟩ := physical_region E.axis (D).left
  obtain ⟨w, hw⟩ := physical_region E.axis (D).right
  have he : v ≠ w := fun he => side_ne (D)
    (hv.symm.trans ((congrArg (CutTree.componentRegion Δ E.axis) he).trans hw))
  have hm : (A).deck ∈ wallStabilizer (A) := (seamWord (D)).property
  have hl : (A).deck • v = v := by
    apply (mem_componentStabilizer_iff Δ E.axis v _).mp
    rw [mem_componentStabilizer_iff_region, hv]
    exact (D).edgeLeft hm
  have hr : (A).deck • w = w := by
    apply (mem_componentStabilizer_iff Δ E.axis w _).mp
    rw [mem_componentStabilizer_iff_region, hw]
    exact (D).edgeRight hm
  have hd : CutTree.componentRegion Δ E.axis (d • v) = d • U := by
    rw [← hv]
    exact componentRegion_move Δ E.axis d v
  have ht : (A).deck • (d • v) = d • v := by
    apply (mem_componentStabilizer_iff Δ E.axis _ _).mp
    rw [mem_componentStabilizer_iff_region, hd]
    exact h
  rw [← hd, ← hv, ← hw]
  exact (wall_dichotomy E (0 : Fin 1) hl hr ht he).imp
    (congrArg (CutTree.componentRegion Δ E.axis)) (congrArg (CutTree.componentRegion Δ E.axis))

theorem torus_free_pair :
    ∃ u w : FN.componentStabilizer (A) (D).left,
      freePair u w ∧ Peripheral puncturedTorus.P (u.val⁻¹ * w.val) ∧
      IsConj (A).deck u.val ∧ IsConj (A).deck w.val := by
  obtain ⟨v, hv⟩ := physical_vertex E.axis (D).left
  rw [← hv]
  exact loop_pair E v (0 : Fin 1) rfl rfl

end Full
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed
