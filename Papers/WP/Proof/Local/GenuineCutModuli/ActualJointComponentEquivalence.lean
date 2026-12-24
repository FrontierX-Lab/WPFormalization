import Papers.WP.Proof.Local.GenuineCutModuli.ActualOpenComponentPartition

/-! The complement in the parent is the refined central piece plus the unchanged leaves. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function
open scoped ENNReal
namespace WP.V5.Stage1.LiteralCutTransplant
open WP WP.External WP.RandomGeometry WP.Critical WP.Critical.PantsCluster
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry
open WP.V5.Critical.DisjointPants WP.V5.Stage1.BorderedClassics
open WP.V5.Stage1.TrueCutExpectation WP.V5.Stage1.MovingEdgeBoundaryCost

universe u v w z
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G} {A : AmbientRealization H}
  {T : MulticurveTopology.{u, v, w, z} G H} {g n k r : ℕ}

open WP.V5.CompetingCuts

open WP.V5.Local.BorderedSource WP.V5.Stage1.OriginalIntersections

set_option maxHeartbeats 1800000 in
-- Preserve the vertex of every actual point of the simultaneous complement.
theorem actual_joint_component_split {o : T.Orbit g n k}
    {X : G.Moduli g n (fun _ => 0)} {α : Fin k → H.Primitive g n X}
    {ha : T.orbitMem o X α} (E : CutComponentRealization A T o X α ha)
    (c : Fin (T.cut o).components)
    (β : Fin r → (E.piece c).model.curves.Primitive)
    (hi : ∀ i, (E.piece c).model.curves.trace (β i) ⊆ intrinsicInterior (E.piece c).model)
    {m : ℕ} (V : Fin m → Set (A.model g n X).surface.Point)
    (hvo : ∀ i, IsOpen (V i)) (hvc : ∀ i, IsConnected (V i))
    (hvd : ∀ i j x, x ∈ V i → x ∈ V j → i = j)
    (hv : ∀ x, x ∈ cutPieceImage (E.piece c) β ↔ ∃ i, x ∈ V i) :
    let π (i) := (A.primitiveEquiv g n X).symm ((E.piece c).primitiveProjection (β i))
    let S := cutComplement A (Fin.append α π)
    ∃ e : ConnectedComponents S ≃ Fin m ⊕ {i // i ≠ c},
      (∀ (x : S) i, x.val ∈ V i → e (ConnectedComponents.mk x) = Sum.inl i) ∧
      (∀ (x : S) (i : {i // i ≠ c}),
        x.val ∈ (E.piece i.val).point '' intrinsicInterior (E.piece i.val).model →
        e (ConnectedComponents.mk x) = Sum.inr i) := by
  intro π S
  let U (i) := (E.piece i).point '' intrinsicInterior (E.piece i).model
  have hu (i) {x} (hx : x ∈ U i) : x ∈ cutComplement A α := by
    rw [show U i = _ from E.image_eq i] at hx
    exact hx.choose
  have hd : ∀ i j x, x ∈ U i → x ∈ U j → i = j := by
    intro i j x hx hy
    rw [show U i = _ from E.image_eq i] at hx
    rw [show U j = _ from E.image_eq j] at hy
    exact hx.choose_spec.symm.trans hy.choose_spec
  have hcut (x) : x ∈ S ↔ x ∈ cutComplement A α ∧
      ∀ i, x ∉ (A.model g n X).curves.trace ((E.piece c).primitiveProjection (β i)) := by
    have hp (i) : A.primitiveEquiv g n X (π i) = (E.piece c).primitiveProjection (β i) :=
      (A.primitiveEquiv g n X).apply_symm_apply _
    constructor
    · intro hx
      exact ⟨fun j => (Fin.append_left α π j) ▸ hx (Fin.castAdd r j),fun i => by
        have h := hx (Fin.natAdd k i)
        rwa [Fin.append_right,hp] at h⟩
    · rintro ⟨hx,hy⟩ i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · rw [Fin.append_left]; exact hx j
      · rw [Fin.append_right,hp]; exact hy j
  refine replacing_one_piece_components S U c V (fun i => (E.piece i).image_open)
    (fun i => ⟨(cut_piece_intrinsicInterior_nonempty E i).image _,(E.piece i).image_connected⟩)
    hd hvo hvc hvd ?_ ?_ ?_
  · intro x
    rw [← hv,hcut]
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,hu c h.1,h.2⟩⟩
  · intro x hx
    have h := ((hcut x).mp hx).1
    refine ⟨E.componentEquiv (ConnectedComponents.mk ⟨x,h⟩),?_⟩
    unfold U
    rw [E.image_eq]
    exact ⟨h,rfl⟩
  · intro i hi' x hx
    refine (hcut x).mpr ⟨hu i hx,?_⟩
    intro j hj
    rw [intrinsicPiece_trace_projection] at hj
    exact hi' (hd i c x hx (image_mono (hi j) hj))

end WP.V5.Stage1.LiteralCutTransplant
