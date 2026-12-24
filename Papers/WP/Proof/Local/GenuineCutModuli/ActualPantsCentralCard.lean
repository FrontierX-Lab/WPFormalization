import Papers.WP.Proof.Local.GenuineCutModuli.ActualMarkedPiecePartition

/-! All noncentral fibres in the original joint gluing have cardinality one. -/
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

variable (AC : AmbientCurveCompatibility A T)
  (Cuts : ActualCutRealizationData A T AC.complete_domain)
  (o : PantsStarOrbit T g n k) (hn : 2 * k ≤ n)
open WP.Critical.ShortConfiguration

open RefinedComponent
open private relativeEdgesInOrder from
  Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.MovingEdgeFixedBorderOrbitCount

theorem pants_joint_vertex_sum (q : T.Orbit g n (k + r))
    (R : (T.cut q).Gluing (retainedOldSlots k r) (T.cut o.val)) :
    let c := (pantsOrbitLabelIso T o).vertexEquiv (0 : Fin (k + 1))
    (T.cut q).components =
      Fintype.card (Vertex R c) + Fintype.card {i // i ≠ c} := by
  classical
  intro c
  let f (v : {v // ¬ R.vertexMap v = c}) : {i // i ≠ c} :=
    ⟨R.vertexMap v.val,v.property⟩
  have hinj : Injective f := by
    intro v w h
    have he : R.vertexMap v.val = R.vertexMap w.val := congrArg Subtype.val h
    obtain ⟨i,hi⟩ := old_pants_exact_leaf o _ v.property
    obtain ⟨a,ha,_⟩ := moving_witness_pants_leaf_unchanged R (T.cut_stable q) i _ hi
    exact Subtype.ext (((ha v.val).mp rfl).trans ((ha w.val).mp he.symm).symm)
  have hsur : Surjective f := by
    rintro ⟨i,hi⟩
    obtain ⟨v,rfl⟩ := R.vertex_surjective i
    exact ⟨⟨v,hi⟩,rfl⟩
  let e := Equiv.ofBijective f ⟨hinj,hsur⟩
  have h := Fintype.card_congr (Equiv.sumCompl (fun v => R.vertexMap v = c))
  rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_congr e] at h
  exact h.symm

set_option maxHeartbeats 1500000 in
-- Cancel the number of old leaves from any actual fixed-border orbit representative.
theorem actual_joint_member_components (RG : MulticurveRestrictionGeometry G H T)
    (p : FixedBorderPantsPoint o) (γ : Fin r → H.Primitive g n p.1)
    (a : T.Orbit g (n - k) r) (ha : fixedBorderOrbitMember AC Cuts o hn p a γ) :
    let c := (pantsOrbitLabelIso T o).vertexEquiv (0 : Fin (k + 1))
    ∃ q : T.Orbit g n (k + r), T.orbitMem q p.1 (Fin.append p.2.val γ) ∧
      (T.cut q).components = (T.cut a).components + Fintype.card {i // i ≠ c} := by
  intro c
  obtain ⟨q,hq,h⟩ := actual_member_canonical_graph AC Cuts o hn RG p γ a ha
  have hOld (i) : Fin.append p.2.val γ (retainedOldSlots k r i) = p.2.val i :=
    Fin.append_left _ _ _
  have hres : RG.restrictOrbit (retainedOldSlots k r) q = o.val := by
    have hm := RG.orbitMem_restrict (retainedOldSlots k r) q _ _ hq
    rw [funext hOld] at hm
    exact orbitMem_unique T _ _ _ _ hm p.2.property
  have hglue := RG.cut_restrict (retainedOldSlots k r) q
  rw [hres] at hglue
  obtain ⟨R⟩ := hglue
  obtain ⟨e,he⟩ := pants_refinement_order_equiv o q R
  obtain ⟨I⟩ := h R e he
  have hh := Fintype.card_congr I.vertexEquiv
  rw [Fintype.card_fin,Fintype.card_fin] at hh
  change Fintype.card (Vertex R c) = (T.cut a).components at hh
  refine ⟨q,hq,?_⟩
  rw [← hh]
  exact pants_joint_vertex_sum o q R

end WP.V5.Stage1.LiteralCutTransplant
