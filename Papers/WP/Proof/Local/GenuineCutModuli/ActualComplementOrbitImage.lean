import Papers.WP.Proof.Local.GenuineCutModuli.ActualComplementOrderedDescriptor

/-! The union of the actual K.11 orbits is exactly the simple interior multicurve locus. -/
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
variable (AC : AmbientCurveCompatibility A T)
  (Cuts : ActualCutRealizationData A T AC.complete_domain)
  (o : PantsStarOrbit T g n k) (hn : 2 * k ≤ n)
open WP.Critical.ShortConfiguration

theorem fixed_border_member_simple_disjoint (p : FixedBorderPantsPoint o)
    (a : T.Orbit g (n - k) r) (γ : Fin r → H.Primitive g n p.1)
    (h : fixedBorderOrbitMember AC Cuts o hn p a γ) :
    (∀ i, H.simple (γ i)) ∧
    Pairwise (fun i j => Disjoint
      ((A.model g n p.1).curves.trace (A.primitiveEquiv g n p.1 (γ i)))
      ((A.model g n p.1).curves.trace (A.primitiveEquiv g n p.1 (γ j)))) := by
  obtain ⟨m, q, ι, τ, hτ, _, _, R, c, _, e, _, hγ, _⟩ := h
  let J := e.trans (Fintype.equivFin (RefinedComponent.Edge R c)).symm
  have he (i) : γ i = τ (J i).val := hγ i
  constructor
  · intro i
    rw [he]
    exact T.orbit_simple q p.1 τ hτ _
  · intro i j hij
    have hne : (J i).val ≠ (J j).val := fun h => hij (J.injective (Subtype.ext h))
    rw [he, he]
    exact (AC.disjoint_iff g n p.1 _ _ ((T.orbit_injective q p.1 τ hτ).ne hne)).mp
      (T.orbit_disjoint q p.1 τ hτ _ _ hne)

set_option maxHeartbeats 4800000 in
-- Retain the literal fixed-border predicate, including the old labels and the refined order.
theorem exists_fixed_border_orbit_iff_interior_simple (RG : MulticurveRestrictionGeometry G H T)
    (p : FixedBorderPantsPoint o) :
    let E := Cuts.cut o.val p.1 p.2.val p.2.property
    let c := (pantsOrbitLabelIso T o).vertexEquiv (0 : Fin (k + 1))
    let Q := E.piece c
    let proj (β : Fin r → Q.model.curves.Primitive) (i : Fin r) :=
      (A.primitiveEquiv g n p.1).symm (Q.primitiveProjection (β i))
    ∀ (β : Fin r → Q.model.curves.Primitive),
      (∀ i, Q.model.curves.trace (β i) ⊆ intrinsicInterior Q.model) →
      ((∃ a : T.Orbit g (n - k) r, fixedBorderOrbitMember AC Cuts o hn p a (proj β)) ↔
      (∀ i, SimpleTrace Q.model (β i)) ∧
      Pairwise (fun i j => Disjoint
        (Q.model.curves.trace (β i)) (Q.model.curves.trace (β j)))) := by
  intro E c Q proj β hi
  constructor
  · rintro ⟨a, ha⟩
    obtain ⟨hs, hd⟩ := fixed_border_member_simple_disjoint AC Cuts o hn p a (proj β) ha
    have he (i) : A.primitiveEquiv g n p.1 (proj β i) = Q.primitiveProjection (β i) :=
      (A.primitiveEquiv g n p.1).apply_symm_apply _
    constructor
    · intro i
      apply intrinsicPiece_simple_of_projection_simple Q
      rw [← he]
      exact (AC.simple_iff g n p.1 _).mp (hs i)
    · intro i j hij
      have h := hd hij
      dsimp only at h
      rw [he, he, intrinsicPiece_trace_projection, intrinsicPiece_trace_projection] at h
      exact Set.disjoint_left.mpr fun x hx hy =>
        Set.disjoint_left.mp h ⟨x, hx, rfl⟩ ⟨x, hy, rfl⟩
  · rintro ⟨hs, hd⟩
    let τ := Fin.append p.2.val (proj β)
    let ι := retainedOldSlots k r
    obtain ⟨hOld, him, q, ⟨hq, ⟨R⟩⟩, _⟩ :=
      actual_complement_joint_orbit AC Cuts o RG p β hi hs hd
    obtain ⟨a, e, he, horder⟩ := actual_fixed_border_ordered_descriptor RG o hn q R
    have hκ : τ ∘ ι = p.2.val := funext hOld
    have ho : T.orbitMem o.val p.1 (τ ∘ ι) := hκ.symm ▸ p.2.property
    refine ⟨a, r, q, ι, τ, hq, hOld, ho, R, c, rfl, e, he, ?_, ?_⟩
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

end WP.V5.Stage1.LiteralCutTransplant
