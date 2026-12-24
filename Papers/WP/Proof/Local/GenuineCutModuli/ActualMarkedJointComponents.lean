import Papers.WP.Proof.Local.GenuineCutModuli.ActualJointWallEndpoints

/-! The marked parts are literal piece images in the actual joint cut, with all leaves retained. -/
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

set_option maxHeartbeats 1500000 in
-- Match the two pointwise vertex readings on one and the same complement.
theorem marked_joint_vertex_images {o : T.Orbit g n k}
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
    ∀ (t : T.Orbit g n (k + r)) (ht : T.orbitMem t X (Fin.append α π))
      (J : CutComponentRealization A T t X (Fin.append α π) ht),
      ∃ Z : (Fin m ⊕ {i // i ≠ c}) ≃ Fin (T.cut t).components,
        (∀ i, V i = (J.piece (Z (.inl i))).point ''
          intrinsicInterior (J.piece (Z (.inl i))).model) ∧
        (∀ i : {i // i ≠ c}, (E.piece i.val).point '' intrinsicInterior (E.piece i.val).model =
          (J.piece (Z (.inr i))).point '' intrinsicInterior (J.piece (Z (.inr i))).model) := by
  intro π t ht J
  let S := cutComplement A (Fin.append α π)
  obtain ⟨e,h₁,h₂⟩ := actual_joint_component_split E c β hi V hvo hvc hvd hv
  let Z := e.symm.trans J.componentEquiv
  have he (x : S) (w) : J.componentEquiv (ConnectedComponents.mk x) = Z w ↔
      e (ConnectedComponents.mk x) = w := by
    rw [show Z w = J.componentEquiv (e.symm w) from rfl,
      J.componentEquiv.injective.eq_iff,Equiv.eq_symm_apply]
  let U (i) := (E.piece i).point '' intrinsicInterior (E.piece i).model
  have hx (x : S) : x.val ∈ cutComplement A α := by
    intro i
    have h := x.property (Fin.castAdd r i)
    rwa [Fin.append_left] at h
  have hw (x : S) (h : x.val ∈ U c) : ∃ i, x.val ∈ V i := by
    apply (hv _).mp
    refine ⟨h,?_⟩
    intro i
    have h' := x.property (Fin.natAdd k i)
    rw [Fin.append_right] at h'
    have hp : A.primitiveEquiv g n X (π i) = (E.piece c).primitiveProjection (β i) :=
      (A.primitiveEquiv g n X).apply_symm_apply _
    rwa [hp] at h'
  let W : Fin m ⊕ {i // i ≠ c} → Set (A.model g n X).surface.Point :=
    Sum.elim V (fun i => U i.val)
  have hW (x : S) : x.val ∈ W (e (ConnectedComponents.mk x)) := by
    let i := E.componentEquiv (ConnectedComponents.mk ⟨x.val,hx x⟩)
    have hi' : x.val ∈ U i := by unfold U; rw [E.image_eq]; exact ⟨_,rfl⟩
    by_cases hic : i = c
    · obtain ⟨j,hj⟩ := hw x (hic ▸ hi')
      rw [h₁ x j hj]
      exact hj
    · rw [h₂ x ⟨i,hic⟩ hi']
      exact hi'
  have hsub (w) : W w ⊆ S := by
    intro x hx'
    have hh : x ∈ cutComplement A α ∧
        ∀ i, x ∉ (A.model g n X).curves.trace ((E.piece c).primitiveProjection (β i)) := by
      cases w with
      | inl j =>
        obtain ⟨hh,hnew⟩ := (hv x).mpr ⟨j,hx'⟩
        rw [E.image_eq] at hh
        exact ⟨hh.choose,hnew⟩
      | inr j =>
        change x ∈ U j.val at hx'
        unfold U at hx'
        rw [E.image_eq] at hx'
        refine ⟨hx'.choose,?_⟩
        intro i h
        rw [intrinsicPiece_trace_projection] at h
        have h' := image_mono (f := (E.piece c).point) (hi i) h
        rw [E.image_eq] at h'
        exact j.property (hx'.choose_spec.symm.trans h'.choose_spec)
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [Fin.append_left]; exact hh.1 j
    · rw [Fin.append_right]
      unfold π
      rw [Equiv.apply_symm_apply]
      exact hh.2 j
  have herr (w) : W w = (J.piece (Z w)).point '' intrinsicInterior (J.piece (Z w)).model := by
    rw [J.image_eq]
    ext x
    constructor
    · intro h
      refine ⟨hsub w h,(he ⟨x,hsub w h⟩ w).mpr ?_⟩
      cases w with
      | inl j => exact h₁ _ j h
      | inr j => exact h₂ _ j h
    · rintro ⟨h,h'⟩
      have hh := hW ⟨x,h⟩
      rwa [(he ⟨x,h⟩ w).mp h'] at hh
  exact ⟨Z,fun i => herr (.inl i),fun i => herr (.inr i)⟩

end WP.V5.Stage1.LiteralCutTransplant
