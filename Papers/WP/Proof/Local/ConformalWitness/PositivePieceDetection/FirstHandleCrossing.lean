import Papers.WP.Proof.Local.ConformalWitness.PositivePieceDetection.InteriorCrossing
import Papers.WP.Proof.Local.ConformalWitness.PositiveCompact.ActualPrimitivePair
import Papers.WP.Proof.Local.ConformalWitness.ActualCrossing.ActualPrimitiveCrossing
import Papers.WP.Proof.External.ConformalStandardFirstHandleCrossing

noncomputable section
open Set Topology
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Local.ConformalWitness.PositivePieceDetection

open WP.V5.Local WP.V5.Local.Representation WP.V5.Stage1
open WP.V5.Local.ConformalWitness.PositiveCompact
open WP.V5.Local.ConformalWitness.ShortNetwork WP.V5.Local.ConformalWitness.Neighborhoods
open WP.V5.Local.ConformalWitness.NonseparatingCurves
open WP.V5.Local.ConformalWitness.IntersectionCandidate
open WP.V5.Local.ConformalWitness.ActualCrossing
open WP.Topology.CanonicalOrientableEuler WP.Topology.StandardOrientable
open WP.Topology.CanonicalOrientableBoundary
open WP.External.ShortLoopStraighteningGeometry WP.External.HyperbolicPacking
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge

/-- The ORIGINAL first two canonical arcs have just their original vertex
in common, for EVERY positive genus and boundary count. -/
theorem first_handle_trace_intersection (p b : ℕ) (hp : 0 < p) :
    (loopOfArc p b (Or.inl hp) (.a ⟨0, hp⟩) rfl).trace ∩
      (loopOfArc p b (Or.inl hp) (.b ⟨0, hp⟩) rfl).trace =
        {vertex p b (Or.inl hp) none} := by
  have hne : (.a ⟨0, hp⟩ : Edge p b) ≠ .b ⟨0, hp⟩ := by intro h; cases h
  ext x
  constructor
  · rintro ⟨⟨t, rfl⟩, ⟨s, hs⟩⟩
    have ht := (canonical_distinct_arc_endpoints p b (Or.inl hp) hne t s hs.symm).1
    change arc p b (.a ⟨0, hp⟩) t = vertex p b (Or.inl hp) none
    rcases ht with h | h
    · rw [h]
      exact arc_start p b (Or.inl hp) (.a ⟨0, hp⟩)
    · rw [h]
      exact arc_finish p b (Or.inl hp) (.a ⟨0, hp⟩)
  · intro hx
    have he : x = vertex p b (Or.inl hp) none := hx
    rw [he]
    exact ⟨⟨0, arc_start p b (Or.inl hp) (.a ⟨0, hp⟩)⟩,
      ⟨0, arc_start p b (Or.inl hp) (.b ⟨0, hp⟩)⟩⟩

/-- Whole crossing is carried through the SAME inclusion using its actual
open interior, not the generally nonopen whole compact embedding. -/
theorem genusLoop_singleCrossing {X : Type} [TopologicalSpace X]
    (K : Set X) (p b : ℕ) (hvalid : 1 ≤ p ∨ 1 ≤ b)
    (E : PairModel K {x | x.val ∈ frontier K} p b)
    (f g : ClosedLoop (Model p b))
    (hfb : f.trace ⊆ (freeSideSet p b)ᶜ) (hgb : g.trace ⊆ (freeSideSet p b)ᶜ)
    (hc : SingleCrossing f g) :
    SingleCrossing (genusLoop K p b hvalid E f) (genusLoop K p b hvalid E g) := by
  let H := genusPairHomeomorph K p b hvalid E
  let F : Model p b → X := fun q => (H.symm q).val
  have hF : IsEmbedding F := IsEmbedding.subtypeVal.comp H.symm.isEmbedding
  have hr : range F = K := by
    ext x
    constructor
    · rintro ⟨q, rfl⟩
      exact (H.symm q).property
    · intro hx
      exact ⟨H ⟨x, hx⟩, congrArg Subtype.val (H.symm_apply_apply ⟨x, hx⟩)⟩
  have ht (a : ClosedLoop (Model p b)) : F '' a.trace = (genusLoop K p b hvalid E a).trace :=
    (range_comp F a.map).symm
  have hC : F '' f.trace ⊆ interior (range F) := by
    rw [hr, ht f]
    exact genusLoop_trace_interior K p b hvalid E f hfb
  have hD : F '' g.trace ⊆ interior (range F) := by
    rw [hr, ht g]
    exact genusLoop_trace_interior K p b hvalid E g hgb
  obtain ⟨q, hi, hq⟩ := hc
  have hh := singleCrossing_embedding_interior F hF f.trace g.trace q hC hD hi hq
  rw [ht f, ht g] at hh
  exact ⟨F q, hh⟩

/-- The first actual curves of the GIVEN positive physical pair cross once.
Only STATIC ordinary B is consumed; all actual K/E transport is OWN. -/
theorem actual_first_handle_singleCrossing {X : Type} [TopologicalSpace X]
    (K : Set X) (p b : ℕ) (hp : 0 < p)
    (E : PairModel K {x | x.val ∈ frontier K} p b) :
    SingleCrossing
      (genusLoop K p b (Or.inl hp) E (loopOfArc p b (Or.inl hp) (.a ⟨0, hp⟩) rfl))
      (genusLoop K p b (Or.inl hp) E (loopOfArc p b (Or.inl hp) (.b ⟨0, hp⟩) rfl)) := by
  apply genusLoop_singleCrossing K p b (Or.inl hp) E
  · rintro _ ⟨t, rfl⟩
    exact loop_arc_avoids_free_boundary p b (Or.inl hp) (.a ⟨0, hp⟩) rfl rfl
      (fun _ h => by cases h) t
  · rintro _ ⟨t, rfl⟩
    exact loop_arc_avoids_free_boundary p b (Or.inl hp) (.b ⟨0, hp⟩) rfl rfl
      (fun _ h => by cases h) t
  · exact ⟨_, first_handle_trace_intersection p b hp,
      OrdinaryModelDictionary.first_handle_crossing p b hp⟩

/-- True geodesic representatives of those SAME original first curves,
on ONE actual lift, retain Simple and whole once crossing. -/
theorem actual_positive_pair_primitive_crossing (Gamma : SurfaceGroup) :
    letI := nativeMetric Gamma
    ∀ (K : Set (OrbitSurface Gamma)) (p b : ℕ) (_hp : 0 < p)
      (_E : PairModel K {x | x.val ∈ frontier K} p b),
      ∃ (l : SL2Lift (Deck Gamma)) (hd : DiscreteTopology l.group)
        (hfree : IsCancelSMul l.group ℍ),
        letI := hd
        letI := hfree
        ∃ u v : PrimitiveAxis (DeckGroup l.group) univ,
          (WP.Geometry.HyperbolicModel.FreeLoops.primitiveLoop l.group u).Simple ∧
          (WP.Geometry.HyperbolicModel.FreeLoops.primitiveLoop l.group v).Simple ∧
          SingleCrossing (WP.Geometry.HyperbolicModel.FreeLoops.primitiveLoop l.group u)
            (WP.Geometry.HyperbolicModel.FreeLoops.primitiveLoop l.group v) := by
  let := nativeMetric Gamma
  intro K p b hp E
  obtain ⟨l, hd, hfree, u, v, hau, hbv, has, hbs, _, _, _, _, _⟩ :=
    actual_positive_compact_primitive_pair Gamma K p b hp E
  let := hd
  let := hfree
  let e := nativeLiftIsometry Gamma l
  let f := genusLoop K p b (Or.inl hp) E (loopOfArc p b (Or.inl hp) (.a ⟨0, hp⟩) rfl)
  let g := genusLoop K p b (Or.inl hp) E (loopOfArc p b (Or.inl hp) (.b ⟨0, hp⟩) rfl)
  let f' := SourceLoops.mapLoop e.symm f
  let g' := SourceLoops.mapLoop e.symm g
  have hs := actual_first_handle_positive Gamma K p b hp E
  have hfs : f'.Simple := (SourceLoops.mapLoop_simple_iff e.symm f).mpr hs.1
  have hgs : g'.Simple := (SourceLoops.mapLoop_simple_iff e.symm g).mpr hs.2.1
  have hc : SingleCrossing f' g' := singleCrossing_mapLoop e.symm f g
    (actual_first_handle_singleCrossing K p b hp E)
  have hus := (SourceLoops.mapLoop_simple_iff e _).mp has
  have hvs := (SourceLoops.mapLoop_simple_iff e _).mp hbs
  have huf := mapLoop_freely_to_source e _ f hau
  have hvg := mapLoop_freely_to_source e _ g hbv
  exact ⟨l, hd, hfree, u, v, hus, hvs,
    OrdinarySingleCrossing.single_crossing.1 l.group f' g' u v hfs hgs hc hus hvs huf hvg⟩

end WP.V5.Local.ConformalWitness.PositivePieceDetection
