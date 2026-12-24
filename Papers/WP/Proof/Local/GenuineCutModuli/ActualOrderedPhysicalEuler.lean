import Papers.WP.Proof.Local.GenuineCutModuli.ActualEulerAndAllEnds

/-! The actual ordered physical injection preserves the full Euler formula at every vertex. -/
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

open private old_label_of_length_reindex from
  Papers.WP.Proof.Critical.DisjointPants.MovingEdgeCanonicalRelativeEnds
open private WP.V5.Critical.DisjointPants.RefinedComponent.labelVertex
  WP.V5.Critical.DisjointPants.RefinedComponent.labelMap
  WP.V5.Critical.DisjointPants.RefinedComponent.endIndex from
  Papers.WP.Proof.Critical.DisjointPants.MovingEdgeRefinedComponent

open private reindexRelativeEnds_boundaryCount from
  Papers.WP.Proof.Critical.DisjointPants.MovingEdgeCanonicalRelativeEnds
open WP.V5.GenuineChildCut

private theorem ordered_relative_boundary_count {N a b : ℕ} (D : MulticurveCutData N a)
    (e : Fin b ≃ Fin a) (x : Fin D.components) :
    (relativeEdgesInOrder D e).boundaryCount x = D.boundaryCount x := by
  apply Fintype.card_congr
  exact Equiv.sumCongr (Equiv.refl _)
    ((Equiv.prodCongr e (Equiv.refl (Fin 2))).subtypeEquiv fun _ => Iff.rfl)

set_option maxHeartbeats 2000000 in
-- Preserve the physical origin of each vertex when recovering the ambient edge.
theorem physical_joint_vertex_euler (RG : MulticurveRestrictionGeometry G H T)
    (p : FixedBorderPantsPoint o) (γ : Fin r → H.Primitive g n p.1)
    (a : T.Orbit g (n - k) r) (ha : fixedBorderOrbitMember AC Cuts o hn p a γ) :
    let c := (pantsOrbitLabelIso T o).vertexEquiv (0 : Fin (k + 1))
    ∃ q : T.Orbit g n (k + r), T.orbitMem q p.1 (Fin.append p.2.val γ) ∧
      ∃ (F : Fin (T.cut a).components → Fin (T.cut q).components) (flip : Fin r → Bool),
        Injective F ∧ (∀ i j, F ((T.cut a).edgeVertex (i, j)) =
          (T.cut q).edgeVertex (Fin.natAdd k i, if flip i then j.rev else j)) ∧
        (∀ x, orderedVertexEuler (T.cut q) (F x) = orderedVertexEuler (T.cut a) x) ∧
        (∀ i : Fin k, ∃ j : Fin 2, (T.cut q).edgeVertex (retainedOldSlots k r i,j) =
          F ((T.cut a).cuspVertex (Fin.castLE (by omega : k ≤ n-k) i))) ∧
        ∀ i : Fin (n-k), ∀ j : {j : Fin n // (T.cut o.val).cuspVertex j = c},
          (Fintype.equivFin ((T.cut o.val).Boundary c)).symm
            (pantsStarActualComplementLabels T o hn i)
            = Sum.inl j → (T.cut q).cuspVertex j.val = F ((T.cut a).cuspVertex i) := by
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
  let J := I.symm
  refine ⟨q,hq,fun v => fineVertex R c (J.vertexEquiv v),J.flip,
    (actual_fine_vertex_injective o q R c).comp J.vertexEquiv.injective,?_,?_,?_,?_⟩
  · intro i j
    dsimp only
    rw [J.edge_eq]
    change fineVertex R c ((descriptor R c).edgeVertex (e i, if J.flip i then j.rev else j)) = _
    simp only [fineVertex,descriptor,Equiv.apply_symm_apply]
    exact congrArg (fun u => (T.cut q).edgeVertex (u, if J.flip i then j.rev else j)) (he i)
  · intro x
    let z := J.vertexEquiv x
    let W := pantsStarRelativeComplementLabels T o hn c rfl
    have hg : (T.cut q).genus (fineVertex R c z) = (T.cut a).genus x := J.genus_eq x
    have hb : (T.cut a).boundaryCount x = (T.cut q).boundaryCount (fineVertex R c z) :=
      (J.boundaryCount_eq x).trans
        ((ordered_relative_boundary_count (reindexRelativeEnds (descriptor R c) W) e z).trans
          ((reindexRelativeEnds_boundaryCount (descriptor R c) W z).trans
            (Fintype.card_congr (boundaryEquiv R c z))))
    unfold orderedVertexEuler
    rw [hb,← hg]
  · intro i
    let I₀ := pantsOrbitLabelIso T o
    let z := if I₀.flip i then (0 : Fin 2).rev else 0
    have he₀ : (T.cut o.val).edgeVertex (i,z) = c := (I₀.edge_eq i 0).symm
    let y : {a : Fin k × Fin 2 // (T.cut o.val).edgeVertex a = c} := ⟨(i,z),he₀⟩
    let W := pantsStarRelativeComplementLabels T o hn c rfl
    have hW : W (Fin.castLE (by omega : k ≤ n-k) i) =
        Fintype.equivFin ((T.cut o.val).Boundary c) (Sum.inr y) :=
      old_label_of_length_reindex _ c _ W
        (pantsStarRelativeComplementLabels_lengths T o hn c rfl) y
    refine ⟨if R.flip i then z.rev else z,?_⟩
    dsimp only
    rw [J.cusp_eq]
    apply (descriptor_retained_half_side_is_marked_end_iff R c _ y).mp
    exact congrArg (descriptor R c).cuspVertex hW.symm
  · intro i j hj
    dsimp only
    rw [J.cusp_eq]
    change _ = fineVertex R c ((descriptor R c).cuspVertex
      (pantsStarActualComplementLabels T o hn i))
    simp only [fineVertex,descriptor,Equiv.apply_symm_apply,
      WP.V5.Critical.DisjointPants.RefinedComponent.endIndex,hj]
    rfl

end WP.V5.Stage1.LiteralCutTransplant
