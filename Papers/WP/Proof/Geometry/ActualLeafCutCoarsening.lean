import Papers.WP.Proof.Geometry.ActualChamberCoarsening
import Papers.WP.Proof.RandomGeometry.V5CuspOpening.ActualSelectedCutoff

/-! Discarding nonincident cuffs from a true leaf retains exactly the
same ambient chamber. This enables the simultaneous P.2 trials to use
cutoffs constructed on independent one-waist completions. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
open Set
open scoped UpperHalfPlane MatrixGroups Topology Classical
universe u v

namespace WP.V5.DenseCapCount
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Stage1.CoherentLift WP.V5.Stage1.TrueCutRecording
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut WP.Geometry.HyperbolicCusps
open WP.V5.Stage1 WP.V5.Stage1.OriginalMarkedCut

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ) (l : SL2Lift (sourceDeck B.surface))
local instance leafCutDiscrete : DiscreteTopology l.group := source_lift_discrete B.surface l
local instance leafCutFree : IsCancelSMul l.group ℍ := source_lift_free B.surface l
variable {n r : ℕ} {W : ℝ} (β : Fin n ≃ ParabolicCuspClass l.group) (σ : Window B r W)
local notation "κ" => nativeTuple B hc l σ
local notation "hI" => nativeTuple_injective B hc l σ
local notation "hS" => nativeTuple_simple B hc l σ
local notation "hD" => nativeTuple_disjoint B hc l σ
local notation "hf" => source_lift_finite_area B.surface hc l
local notation "F" => MarkedCut.orderedCut l.group κ
local notation "P" c:max => WP.V5.Stage1.TrueCutRecording.piece B hc l β σ c
local notation "φ" => sourceIsometry B.surface hc l

/-- The literal marked boundary incidences control the entire frontier
of the native chamber, including all physical waist points. -/
theorem native_marked_cut_child_frontier_retained
    (c : Fin (descriptor B hc l β σ).components) (J : Finset (Fin r))
    (hIff : ∀ e : Fin r × Fin 2, (descriptor B hc l β σ).edgeVertex e = c → e.1 ∈ J) :
    let z := nativeMarkedCutChildPoint B hc l β σ c
    frontier (ambientComponentImage l.group F z) ⊆ cutTrace l.group (J.image κ) := by
  classical
  let z := nativeMarkedCutChildPoint B hc l β σ c
  let Q := MarkedCut.pieceAt l.group κ hI hS hD hf β c
  let S := ambientComponentImage l.group F z
  have hImg : φ '' S = (P c).point '' intrinsicInterior (P c).model := by
    change φ '' S = (IntrinsicULift.sourcePiece B hc l Q).point ''
      intrinsicInterior (IntrinsicULift.sourcePiece B hc l Q).model
    rw [IntrinsicULift.sourcePiece_image]
    change φ '' S = φ '' (closedPieceAmbientMap l.group F z ''
      intrinsicInterior (OriginalBD.borderedGeometry l.group F z _ hf
        (MarkedCut.orderedCut_simple l.group κ hS) (MarkedCut.orderedCut_disjoint l.group κ hD)))
    exact congrArg (fun U : Set (OrbitSurface l.group) => φ '' U)
      (IntrinsicBoundary.ambient_image_interior l.group F z _ hf _ _).symm
  have hFF := (φ).toHomeomorph.image_frontier S
  change φ '' frontier S = frontier (φ '' S) at hFF
  have hFrontEq : frontier ((P c).point '' intrinsicInterior (P c).model) =
      ⋃ j, B.curves.trace ((P c).primitiveProjection ((P c).boundary.curve j)) :=
    (pieceAt_region B hc l κ hI hS hD β c).frontier_image
  rw [hImg,hFrontEq] at hFF
  change frontier S ⊆ cutTrace l.group (J.image κ)
  intro q hq
  have hFront : φ q ∈ ⋃ j, B.curves.trace ((P c).primitiveProjection ((P c).boundary.curve j)) := by
    rw [←hFF]
    exact mem_image_of_mem _ hq
  obtain ⟨j,hj⟩ := mem_iUnion.mp hFront
  let e := halfSideEquiv B hc l κ hI hS hD β c j
  have hE : e.val.1 ∈ J := hIff e.val e.property
  have hEq : (P c).primitiveProjection ((P c).boundary.curve j) =
      (primitiveEquiv B.surface hc B.curves l).symm (κ e.val.1) :=
    WP.V5.Stage1.OriginalMarkedCut.boundary_eq B hc l κ hI hS hD β c j
  rw [hEq] at hj
  rw [←primitiveEquiv_trace B.surface hc B.curves l,Equiv.apply_symm_apply] at hj
  exact ⟨κ e.val.1,Finset.mem_image.mpr ⟨e.val.1,hE,rfl⟩,
    ((φ).injective.mem_set_image).mp hj⟩

/-- The singleton cuts of true leaves have pairwise disjoint actual open
chambers, and each has precisely the same image as its joint-cut leaf. -/
theorem native_marked_cut_leaf_singleton_chambers
    (c : Fin r → Fin (descriptor B hc l β σ).components) (hcI : Function.Injective c)
    (hIff : ∀ i (e : Fin r × Fin 2), (descriptor B hc l β σ).edgeVertex e = c i → e.1 = i) :
    ∃ z : Fin r → ℍ,
      (∀ i, z i ∈ cutOpen l.group {κ i} ∧
        ambientComponentImage l.group {κ i} (z i) =
          ambientComponentImage l.group F (nativeMarkedCutChildPoint B hc l β σ (c i))) ∧
      Pairwise fun i j => Disjoint (ambientComponentImage l.group {κ i} (z i))
        (ambientComponentImage l.group {κ j} (z j)) := by
  let e := MarkedCut.componentEquiv l.group κ hI hS hD hf β
  let v : Fin r → GlobalFactory.Components l.group F := e.symm ∘ c
  let T (i : Fin r) : Finset (Classes.Primitive l.group) := {κ i}
  have hT (i : Fin r) : T i ⊆ F := by
    intro x hx
    have hx' : x = κ i := Finset.mem_singleton.mp hx
    subst x
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ i,rfl⟩
  have hFront (i : Fin r) : frontier (GlobalFactory.componentImage l.group F (v i)) ⊆
      cutTrace l.group (T i) := by
    have h := native_marked_cut_child_frontier_retained B hc l β σ (c i) {i}
      (fun e he => Finset.mem_singleton.mpr (hIff i e he))
    rw [Finset.image_singleton] at h
    exact h
  let z (i : Fin r) := GlobalFactory.lift l.group (T i)
    (GlobalFactory.nativeCoarsenVertex l.group F (T i) (hT i) (v i))
  refine ⟨z,fun i => ⟨GlobalFactory.lift_mem l.group (T i) _,?_⟩,?_⟩
  · exact GlobalFactory.native_coarse_chamber_eq_of_frontier l.group F (T i) (hT i) (v i) (hFront i)
  · exact GlobalFactory.native_coarse_chambers_pairwise_disjoint l.group F T hT v
      (e.symm.injective.comp hcI) hFront

open WP.RandomGeometry in
/-- The actual planar star gives disjoint open pieces on the same parent
for its individual opened waists. The graph incidence and the chamber
identification are both part of the conclusion's geometric proof. -/
theorem native_marked_planar_star_singleton_chambers {g : ℕ} (k : Fin r → ℕ)
    (f : PlanarLabelBlocks n r k)
    (I : (generalPlanarStarCut g n r k f).Isomorphism (descriptor B hc l β σ)) :
    ∃ z : Fin r → ℍ,
      (∀ i, z i ∈ cutOpen l.group {κ i} ∧
        ambientComponentImage l.group {κ i} (z i) =
          ambientComponentImage l.group F
            (nativeMarkedCutChildPoint B hc l β σ (I.vertexEquiv i.succ))) ∧
      Pairwise fun i j => Disjoint (ambientComponentImage l.group {κ i} (z i))
        (ambientComponentImage l.group {κ j} (z j)) := by
  apply native_marked_cut_leaf_singleton_chambers B hc l β σ
    (fun i => I.vertexEquiv i.succ) (I.vertexEquiv.injective.comp (Fin.succ_injective _))
  intro i e he
  have h := (I.symm.edge_eq e.1 e.2).symm.trans
    ((congrArg I.vertexEquiv.symm he).trans (I.vertexEquiv.symm_apply_apply i.succ))
  let b := if I.symm.flip e.1 then e.2.rev else e.2
  change (if b = 0 then (0 : Fin (r+1)) else e.1.succ) = i.succ at h
  by_cases hz : b = 0
  · rw [ite_eq_left hz] at h
    exact (Fin.succ_ne_zero i h.symm).elim
  · rw [ite_eq_right hz] at h
    exact Fin.succ_injective r h

end WP.V5.DenseCapCount
