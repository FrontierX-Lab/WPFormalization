import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.MovingEdgeFixedBorderClassical
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalRankZeroCut

/-! Empty relative orbit on the actual marked complement. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function MeasureTheory
open scoped ENNReal
namespace WP.V5.Stage1.LiteralCutTransplant
open WP WP.External WP.RandomGeometry WP.Critical WP.Critical.PantsCluster
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Critical.DisjointPants WP.V5.Stage1.SupportFilling
open WP.V5.Stage1.TrueCutExpectation WP.V5.Stage1.MovingEdgeBoundaryCost WP.V5.GenuineChildCut

open private relativeEdgesInOrder
 from Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.MovingEdgeFixedBorderOrbitCount

universe u v w z
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G} {A : AmbientRealization H}
  {T : MulticurveTopology.{u, v, w, z} G H}
  (AC : AmbientCurveCompatibility A T) (Cuts : ActualCutRealizationData A T AC.complete_domain)
  {g n k : ℕ} (o : PantsStarOrbit T g n k) (hn : 2 * k ≤ n)

private def no_edges_removed (D : MulticurveCutData n k) :
    D.Gluing (Function.Embedding.refl (Fin k)) D where
  vertexMap := id
  vertex_surjective := Function.surjective_id
  flip _ := false
  cusp_eq _ := rfl
  edge_eq _ _ := rfl
  deleted_same_vertex e he := (he ⟨e, rfl⟩).elim
  fiber_connected a b h := by
    change a = b at h
    subst b
    exact Relation.ReflTransGen.refl
  genus_euler c := by
    have h : ∀ i : Fin k, i ∈ Set.range (Function.Embedding.refl (Fin k)) :=
      fun i => ⟨i, rfl⟩
    have heq : (Finset.univ.filter fun x : Fin D.components => x = c) = {c} := by
      ext x
      simp
    simp [h, heq]

set_option maxHeartbeats 2200000 in
-- The refined descriptor has dependent labels on the original central component.
theorem empty_fixed_border_orbit_member (p : FixedBorderPantsPoint o)
    (a : T.Orbit g (n - k) 0) (γ : Fin 0 → H.Primitive g n p.1) :
    fixedBorderOrbitMember AC Cuts o hn p a γ := by
  classical
  let ι := Function.Embedding.refl (Fin k)
  let R := no_edges_removed (T.cut o.val)
  let c := (pantsOrbitLabelIso T o).vertexEquiv (0 : Fin (k + 1))
  let Q := RefinedComponent.descriptor R c
  let Z := pantsStarRelativeComplementLabels T o hn c rfl
  have h0 : Fintype.card (RefinedComponent.Edge R c) = 0 :=
    Fintype.card_eq_zero_iff.mpr ⟨fun j => j.property.1 ⟨j.val, rfl⟩⟩
  let e := finCongr h0.symm
  let D := relativeEdgesInOrder (reindexRelativeEnds Q Z) e
  have hCon : D.ConnectedWithin Finset.univ := by
    have h := RefinedComponent.descriptor_connected R c
    refine ⟨h.1, fun x hx y hy => ?_⟩
    have path := h.2 x hx y hy
    induction path with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ step _ =>
      obtain ⟨_, _, i, _⟩ := step
      exact (e.symm i).elim0
  have hgen : (T.cut o.val).genus c = g :=
    ((pantsOrbitLabelIso T o).genus_eq (0 : Fin (k + 1))).trans (by simp [pantsCutGraph])
  have hEu : (∑ j, D.genus j) + 0 + 1 = g + D.components := by
    have he : (∑ j, D.genus j) + Fintype.card (RefinedComponent.Edge R c) + 1 =
        (T.cut o.val).genus c + D.components :=
      RefinedComponent.descriptor_genus_euler R c
    exact (congrArg (fun m => (∑ j, D.genus j) + m + 1) h0.symm).trans
      (he.trans (congrArg (fun m => m + D.components) hgen))
  have heq : D = T.cut a := (eq_emptyCutDescriptor D hCon hEu).trans
    (eq_emptyCutDescriptor (T.cut a) (T.cut_connected a) (T.cut_euler a)).symm
  have hIso : Nonempty (D.Isomorphism (T.cut a)) := by
    rw [heq]
    exact ⟨MulticurveCutData.Isomorphism.refl _⟩
  exact ⟨0, o.val, ι, p.2.val, p.2.property, fun _ => rfl, p.2.property, R,
    c, rfl, e, hIso, fun i => i.elim0, fun i => i.elim0⟩

theorem fixed_border_orbit_empty_count (p : FixedBorderPantsPoint o)
    (a : T.Orbit g (n - k) 0) (b : ℝ) (hb : 0 ≤ b) :
    fixedBorderOrbitSimplexCount AC Cuts o hn p a b = 1 := by
  let C := {γ : Fin 0 → H.Primitive g n p.1 //
    fixedBorderOrbitMember AC Cuts o hn p a γ ∧ (∑ i, H.length (γ i)) ≤ b}
  let t : C := ⟨fun i => i.elim0, empty_fixed_border_orbit_member AC Cuts o hn p a _,
    by simpa using hb⟩
  let _ : Unique C := ⟨⟨t⟩, fun _ => Subsingleton.elim _ _⟩
  change (Nat.card C : ℝ≥0∞) = 1
  rw [Nat.card_unique, Nat.cast_one]

end WP.V5.Stage1.LiteralCutTransplant
