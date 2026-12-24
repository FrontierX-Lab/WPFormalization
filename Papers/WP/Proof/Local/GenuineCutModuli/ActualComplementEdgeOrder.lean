import Papers.WP.Proof.Local.GenuineCutModuli.ActualComplementJointOrbit
import Papers.WP.Proof.Critical.DisjointPants.MovingEdgePreservedPants

/-! All appended edges lie in the complement, with exactly their original order. -/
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

theorem pants_refinement_new_edge_central (o : PantsStarOrbit T g n k)
    (q : T.Orbit g n (k + r)) (R : (T.cut q).Gluing (retainedOldSlots k r) (T.cut o.val))
    (i : Fin (k + r)) (hi : i ∉ range (retainedOldSlots k r)) :
    R.vertexMap ((T.cut q).edgeVertex (i, 0)) =
      (pantsOrbitLabelIso T o).vertexEquiv (0 : Fin (k + 1)) := by
  classical
  let E := T.cut o.val
  let D := T.cut q
  let I := pantsOrbitLabelIso T o
  let f := pantsOrbitLabel T o
  let c₀ := I.vertexEquiv (0 : Fin (k + 1))
  have hLeaf (c : Fin E.components) (hc : c ≠ c₀) : ∃ j, PantsLeafData E j c := by
    let b := I.vertexEquiv.symm c
    have hb : I.vertexEquiv b = c := I.vertexEquiv.apply_symm_apply c
    obtain ⟨j,hj⟩ : ∃ j : Fin k, j.succ = b := by
      refine ⟨b.pred ?_, Fin.succ_pred _ _⟩
      exact fun he => hc (hb.symm.trans (congrArg I.vertexEquiv he))
    have he : I.vertexEquiv j.succ = c := (congrArg I.vertexEquiv hj).trans hb
    have hP := pantsStar_leafData g n k f j
    have hs : I.vertices {j.succ} = {c} := by simp [MulticurveCutData.Isomorphism.vertices, he]
    refine ⟨j, ⟨?_, ?_, ?_, ?_⟩⟩
    · rw [←he, I.genus_eq]
      exact hP.genus_zero
    · rw [←hs, I.cuspSet_vertices]
      exact hP.two_cusps
    · rw [←hs, I.internalEdges_vertices]
      exact hP.no_internal
    · rw [←hs, I.crossingEdges_vertices]
      exact hP.crossing
  by_contra hn
  let c := R.vertexMap (D.edgeVertex (i, 0))
  obtain ⟨j, hj⟩ := hLeaf c hn
  obtain ⟨a, ha, hp, _⟩ :=
    moving_witness_pants_leaf_unchanged R (T.cut_stable q) j c hj
  have ha₀ : D.edgeVertex (i, 0) = a := (ha _).mp rfl
  have ha₁ : D.edgeVertex (i, 1) = a := (ha _).mp (R.deleted_same_vertex i hi).symm
  have hmem : i ∈ D.internalEdges {a} := by
    simp [MulticurveCutData.internalEdges, ha₀, ha₁]
  exact Finset.notMem_empty i (hp.no_internal ▸ hmem)

theorem pants_refinement_order_equiv (o : PantsStarOrbit T g n k)
    (q : T.Orbit g n (k + r)) (R : (T.cut q).Gluing (retainedOldSlots k r) (T.cut o.val)) :
    let c := (pantsOrbitLabelIso T o).vertexEquiv (0 : Fin (k + 1))
    ∃ e : Fin r ≃ Fin (Fintype.card (RefinedComponent.Edge R c)),
      ∀ i, ((Fintype.equivFin (RefinedComponent.Edge R c)).symm (e i)).val = Fin.natAdd k i := by
  intro c
  have hnew (i : Fin r) : Fin.natAdd k i ∉ range (retainedOldSlots k r) := by
    rintro ⟨j, h⟩
    have h' := congrArg Fin.val h
    change j.val = k + i.val at h'
    omega
  let f : Fin r → RefinedComponent.Edge R c := fun i =>
    ⟨Fin.natAdd k i, hnew i, pants_refinement_new_edge_central o q R _ (hnew i)⟩
  have hf : Bijective f := by
    constructor
    · intro i j he
      have h := congrArg (fun y => y.val.val) he
      change k + i.val = k + j.val at h
      exact Fin.ext (Nat.add_left_cancel h)
    · rintro ⟨j, hj⟩
      revert hj
      refine Fin.addCases (fun i hi => ?_) (fun i _ => ?_) j
      · exact False.elim (hi.1 ⟨i, rfl⟩)
      · exact ⟨i, Subtype.ext rfl⟩
  refine ⟨(Equiv.ofBijective f hf).trans (Fintype.equivFin _), fun i => ?_⟩
  rw [Equiv.trans_apply, Equiv.symm_apply_apply]
  rfl

end WP.V5.Stage1.LiteralCutTransplant
