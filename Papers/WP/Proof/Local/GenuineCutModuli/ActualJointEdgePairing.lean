import Papers.WP.Proof.Local.GenuineCutModuli.ActualMarkedJointComponents

/-! Recover the two physical endpoints of an ordered internal edge from its contact point. -/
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

set_option maxHeartbeats 1500000 in
-- A point on a new trace lies in the old open centre, so no unchanged leaf can touch it.
theorem joint_edge_pairing (AC : AmbientCurveCompatibility A T)
    (Cuts : ActualCutRealizationData A T AC.complete_domain)
    {o : T.Orbit g n k}
    {X : G.Moduli g n (fun _ => 0)} {α : Fin k → H.Primitive g n X}
    {ha : T.orbitMem o X α} (E : CutComponentRealization A T o X α ha)
    (c : Fin (T.cut o).components)
    (β : Fin r → (E.piece c).model.curves.Primitive)
    (hi : ∀ i, (E.piece c).model.curves.trace (β i) ⊆ intrinsicInterior (E.piece c).model)
    {m : ℕ} (V : Fin m → Set (A.model g n X).surface.Point)
    (i : Fin r) (a : Fin 2 → Fin m)
    (h : ∃ z ∈ (A.model g n X).curves.trace ((E.piece c).primitiveProjection (β i)),
      ∀ j, z ∈ closure (V j) ↔ ∃ s, a s = j) :
    let π (i) := (A.primitiveEquiv g n X).symm ((E.piece c).primitiveProjection (β i))
    ∀ (t : T.Orbit g n (k + r)) (ht : T.orbitMem t X (Fin.append α π)),
      let J := Cuts.cut t X (Fin.append α π) ht
      ∀ Z : (Fin m ⊕ {j // j ≠ c}) ≃ Fin (T.cut t).components,
        (∀ j, V j = (J.piece (Z (.inl j))).point ''
          intrinsicInterior (J.piece (Z (.inl j))).model) →
        (∀ j : {j // j ≠ c}, (E.piece j.val).point '' intrinsicInterior (E.piece j.val).model =
          (J.piece (Z (.inr j))).point '' intrinsicInterior (J.piece (Z (.inr j))).model) →
        ∃ f : Bool, ∀ j, Z (.inl (a j)) =
          (T.cut t).edgeVertex (Fin.natAdd k i,if f then j.rev else j) := by
  intro π t ht J Z hV hU
  obtain ⟨z,hz,he⟩ := h
  have hz' : z ∈ (A.model g n X).curves.trace
      (A.primitiveEquiv g n X (Fin.append α π (Fin.natAdd k i))) := by
    rw [Fin.append_right]
    unfold π
    rwa [Equiv.apply_symm_apply]
  have hpoint := joint_cut_contact_readout AC Cuts t X (Fin.append α π) ht (Fin.natAdd k i) hz'
  apply two_sides_order (fun j => Z (.inl (a j))) (fun j =>
    (T.cut t).edgeVertex (Fin.natAdd k i,j))
  intro w
  have hpoint' : z ∈ closure ((J.piece w).point '' intrinsicInterior (J.piece w).model) ↔
      ∃ j, (T.cut t).edgeVertex (Fin.natAdd k i,j) = w := hpoint w
  rw [← hpoint']
  obtain ⟨j|j,rfl⟩ := Z.surjective w
  · rw [← hV,he]
    simp only [Z.injective.eq_iff,Sum.inl.injEq]
  · constructor
    · rintro ⟨s,hs⟩
      exact False.elim (Sum.inl_ne_inr (Z.injective hs))
    · intro hcl
      rw [← hU] at hcl
      rw [intrinsicPiece_trace_projection] at hz
      have hmem := image_mono (f := (E.piece c).point) (hi i) hz
      obtain ⟨y,hy,hy'⟩ := mem_closure_iff.mp hcl _ (E.piece c).image_open hmem
      rw [E.image_eq] at hy hy'
      exact False.elim (j.property (hy'.choose_spec.symm.trans hy.choose_spec))

end WP.V5.Stage1.LiteralCutTransplant
