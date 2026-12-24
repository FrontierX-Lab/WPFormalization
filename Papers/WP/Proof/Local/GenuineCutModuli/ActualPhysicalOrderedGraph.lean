import Papers.WP.Proof.Local.GenuineCutModuli.ActualMemberCanonicalGraph

/-! One actual labelled graph decides membership in every prescribed K.11 orbit. -/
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

set_option maxHeartbeats 3000000 in
-- Keep the original projected tuple when changing from witnesses to the canonical joint cut.
theorem physical_ordered_graph_readout (RG : MulticurveRestrictionGeometry G H T)
    (p : FixedBorderPantsPoint o) :
    let E := Cuts.cut o.val p.1 p.2.val p.2.property
    let c := (pantsOrbitLabelIso T o).vertexEquiv (0 : Fin (k + 1))
    let Q := E.piece c
    let proj (β : Fin r → Q.model.curves.Primitive) (i : Fin r) :=
      (A.primitiveEquiv g n p.1).symm (Q.primitiveProjection (β i))
    ∀ (β : Fin r → Q.model.curves.Primitive),
      (∀ i, Q.model.curves.trace (β i) ⊆ intrinsicInterior Q.model) →
      (∀ i, SimpleTrace Q.model (β i)) →
      Pairwise (fun i j => Disjoint
        (Q.model.curves.trace (β i)) (Q.model.curves.trace (β j))) →
      ∃ (q : T.Orbit g n (k + r)),
        T.orbitMem q p.1 (Fin.append p.2.val (proj β)) ∧
        ∃ (R : (T.cut q).Gluing (retainedOldSlots k r) (T.cut o.val))
          (e : Fin r ≃ Fin (Fintype.card (Edge R c))),
          (∀ i, ((Fintype.equivFin (Edge R c)).symm (e i)).val = Fin.natAdd k i) ∧
          ∀ a : T.Orbit g (n - k) r,
            fixedBorderOrbitMember AC Cuts o hn p a (proj β) ↔
            Nonempty ((relativeEdgesInOrder (reindexRelativeEnds (descriptor R c)
              (pantsStarRelativeComplementLabels T o hn c rfl)) e).Isomorphism (T.cut a)) := by
  intro E c Q proj β hi hs hd
  obtain ⟨hOld, him, q, ⟨hq, ⟨R⟩⟩, _⟩ :=
    actual_complement_joint_orbit AC Cuts o RG p β hi hs hd
  obtain ⟨e, horder⟩ := pants_refinement_order_equiv o q R
  refine ⟨q, hq, R, e, horder, fun a => ?_⟩
  constructor
  · intro h
    obtain ⟨q', hq', hcanon⟩ :=
      actual_member_canonical_graph AC Cuts o hn RG p (proj β) a h
    have heq := orbitMem_unique T q' q p.1 (Fin.append p.2.val (proj β)) hq' hq
    subst q'
    exact hcanon R e horder
  · intro he
    let τ := Fin.append p.2.val (proj β)
    let ι := retainedOldSlots k r
    have hκ : τ ∘ ι = p.2.val := funext hOld
    have ho : T.orbitMem o.val p.1 (τ ∘ ι) := hκ.symm ▸ p.2.property
    refine ⟨r, q, ι, τ, hq, hOld, ho, R, c, rfl, e, he, ?_, ?_⟩
    · intro j
      rw [horder]
      exact (Fin.append_right p.2.val (proj β) j).symm
    · let f (s : {κ : Fin k → H.Primitive g n p.1 // T.orbitMem o.val p.1 κ}) :=
        (Cuts.cut o.val p.1 s.val s.property).piece c
      have heq : (Cuts.cut o.val p.1 (τ ∘ ι) ho).piece c = Q :=
        congrArg f (show (⟨τ ∘ ι, ho⟩ : {κ // T.orbitMem o.val p.1 κ}) = p.2 from
          Subtype.ext hκ)
      rw [heq]
      exact him

theorem physical_ordered_orbit_unique (RG : MulticurveRestrictionGeometry G H T)
    (p : FixedBorderPantsPoint o) :
    let E := Cuts.cut o.val p.1 p.2.val p.2.property
    let c := (pantsOrbitLabelIso T o).vertexEquiv (0 : Fin (k + 1))
    let Q := E.piece c
    let proj (β : Fin r → Q.model.curves.Primitive) (i : Fin r) :=
      (A.primitiveEquiv g n p.1).symm (Q.primitiveProjection (β i))
    ∀ (β : Fin r → Q.model.curves.Primitive),
      (∀ i, Q.model.curves.trace (β i) ⊆ intrinsicInterior Q.model) →
      ((∃! a : T.Orbit g (n - k) r, fixedBorderOrbitMember AC Cuts o hn p a (proj β)) ↔
      (∀ i, SimpleTrace Q.model (β i)) ∧
      Pairwise (fun i j => Disjoint
        (Q.model.curves.trace (β i)) (Q.model.curves.trace (β j)))) := by
  intro E c Q proj β hi
  have h := exists_fixed_border_orbit_iff_interior_simple AC Cuts o hn RG p β hi
  constructor
  · exact fun he => h.mp he.exists
  · intro hs
    obtain ⟨a, ha⟩ := h.mpr hs
    obtain ⟨_, _, _, _, _, hm⟩ := physical_ordered_graph_readout AC Cuts o hn RG p β hi hs.1 hs.2
    refine ⟨a, ha, ?_⟩
    intro b hb
    obtain ⟨I⟩ := (hm a).mp ha
    obtain ⟨J⟩ := (hm b).mp hb
    exact T.cut_classifies b a ⟨J.symm.trans I⟩

end WP.V5.Stage1.LiteralCutTransplant
