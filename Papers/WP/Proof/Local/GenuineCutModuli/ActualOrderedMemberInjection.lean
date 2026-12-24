import Papers.WP.Proof.Local.GenuineCutModuli.ActualOrderedEdgeMatching

/-! Read the original relative edge endpoints inside the canonical actual joint cut. -/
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

set_option maxHeartbeats 1700000 in
-- Preserve the physical origin of each vertex when recovering the ambient edge.
theorem physical_orbit_joint_injection (RG : MulticurveRestrictionGeometry G H T)
    (p : FixedBorderPantsPoint o) (γ : Fin r → H.Primitive g n p.1)
    (a : T.Orbit g (n - k) r) (ha : fixedBorderOrbitMember AC Cuts o hn p a γ) :
    ∃ q : T.Orbit g n (k + r), T.orbitMem q p.1 (Fin.append p.2.val γ) ∧
      ∃ (F : Fin (T.cut a).components → Fin (T.cut q).components) (flip : Fin r → Bool),
        Injective F ∧ ∀ i j, F ((T.cut a).edgeVertex (i, j)) =
          (T.cut q).edgeVertex (Fin.natAdd k i, if flip i then j.rev else j) := by
  let c := (pantsOrbitLabelIso T o).vertexEquiv (0 : Fin (k + 1))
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
    (actual_fine_vertex_injective o q R c).comp J.vertexEquiv.injective,?_⟩
  intro i j
  dsimp only
  rw [J.edge_eq]
  change fineVertex R c ((descriptor R c).edgeVertex (e i, if J.flip i then j.rev else j)) = _
  simp only [fineVertex,descriptor,Equiv.apply_symm_apply]
  exact congrArg (fun u => (T.cut q).edgeVertex (u, if J.flip i then j.rev else j)) (he i)

end WP.V5.Stage1.LiteralCutTransplant
