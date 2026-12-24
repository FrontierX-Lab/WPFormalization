import Papers.WP.Proof.Local.GenuineCutModuli.ActualInterleavedCutSlots

/-! Read every witness on the same appended actual cut with its original labels. -/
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

set_option maxHeartbeats 2200000 in
-- The physical witness has an arbitrary dependent total arity and a full edge permutation.
theorem actual_member_canonical_graph (RG : MulticurveRestrictionGeometry G H T)
    (p : FixedBorderPantsPoint o) (γ : Fin r → H.Primitive g n p.1)
    (a : T.Orbit g (n - k) r) (h : fixedBorderOrbitMember AC Cuts o hn p a γ) :
    let c := (pantsOrbitLabelIso T o).vertexEquiv (0 : Fin (k + 1))
    ∃ q' : T.Orbit g n (k + r), T.orbitMem q' p.1 (Fin.append p.2.val γ) ∧
      ∀ (S : (T.cut q').Gluing (retainedOldSlots k r) (T.cut o.val))
        (e' : Fin r ≃ Fin (Fintype.card (Edge S c))),
        (∀ i, ((Fintype.equivFin (Edge S c)).symm (e' i)).val = Fin.natAdd k i) →
        Nonempty ((relativeEdgesInOrder (reindexRelativeEnds (descriptor S c)
          (pantsStarRelativeComplementLabels T o hn c rfl)) e').Isomorphism (T.cut a)) := by
  intro c
  obtain ⟨m, q, ι, τ, hτ, hOld, _, R, c₀, hc, e, ⟨I⟩, hγ, _⟩ := h
  subst c₀
  have hm : m = r := by
    obtain ⟨σ, _⟩ := witness_slot_bijection o q R e
    have hc := Fintype.card_congr σ
    simp only [Fintype.card_fin] at hc
    omega
  subst m
  obtain ⟨σ, hσ, hnew⟩ := witness_slot_bijection o q R e
  let q' := RG.restrictOrbit σ.toEmbedding q
  have heq : (fun j => τ (σ.toEmbedding j)) = Fin.append p.2.val γ := by
    funext j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · change τ (σ (retainedOldSlots k r i)) = _
      rw [hσ, hOld, Fin.append_left]
    · change τ (σ (Fin.natAdd k i)) = _
      rw [hnew, Fin.append_right]
      exact (hγ i).symm
  have hq' := RG.orbitMem_restrict σ.toEmbedding q p.1 τ hτ
  rw [heq] at hq'
  refine ⟨q', hq', ?_⟩
  intro S e' he'
  obtain ⟨L⟩ := RG.cut_restrict σ.toEmbedding q
  obtain ⟨J⟩ := joint_ordered_relative_isomorphism o q q' R S σ L c hσ
    (pantsStarRelativeComplementLabels T o hn c rfl) e e' (fun i => by rw [he', hnew])
  exact ⟨J.symm.trans I⟩

end WP.V5.Stage1.LiteralCutTransplant
