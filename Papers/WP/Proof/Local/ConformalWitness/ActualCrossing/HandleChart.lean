import Papers.WP.Proof.Local.ConformalWitness.ActualCrossing.CrossingTransport
import Papers.WP.Proof.Local.ConformalWitness.IntersectionCandidate.OrdinaryTargets
import Papers.WP.Proof.Local.ConformalWitness.LoopSeparation.ActualLoops

noncomputable section
open Set Topology

namespace WP.V5.Local.ConformalWitness.ActualCrossing

open WP.V5.Local.ConformalWitness.IntersectionCandidate
open WP.V5.Local.ConformalWitness.NonseparatingCurves
open WP.V5.Local.ConformalWitness.LoopSeparation
open WP.Topology.CanonicalOrientableEuler WP.Topology.StandardOrientable
open WP.External.ShortLoopStraighteningGeometry

/-- Pure original polygon trace intersection, reusing complete actual fibers.
No transverse chart is inferred merely from this singleton equality. -/
theorem standard_trace_intersection : loopA.trace ∩ loopB.trace =
    {vertex 1 1 (Or.inl le_rfl) none} := by
  have hbase : loopA.circleMap (Quot.mk loopCircleEndpoint 0) =
      vertex 1 1 (Or.inl le_rfl) none := by
    change arc 1 1 (.a 0) 0 = vertex 1 1 (Or.inl le_rfl) none
    exact arc_start 1 1 (Or.inl le_rfl) (.a 0)
  have hbaseB : loopB.circleMap (Quot.mk loopCircleEndpoint 0) =
      vertex 1 1 (Or.inl le_rfl) none := by
    change arc 1 1 (.b 0) 0 = vertex 1 1 (Or.inl le_rfl) none
    exact arc_start 1 1 (Or.inl le_rfl) (.b 0)
  ext x
  constructor
  · rintro ⟨⟨t, rfl⟩, ⟨s, hs⟩⟩
    have hh : loopA.circleMap (Quot.mk loopCircleEndpoint t) =
        loopB.circleMap (Quot.mk loopCircleEndpoint s) := hs.symm
    have ht := (loopA_loopB_only_root _ _ hh).1
    change loopA.map t = vertex 1 1 (Or.inl le_rfl) none
    exact (congrArg loopA.circleMap ht).trans hbase
  · intro hx
    have he : x = vertex 1 1 (Or.inl le_rfl) none := hx
    rw [he]
    exact ⟨⟨0, hbase⟩, ⟨0, hbaseB⟩⟩

/-- OWN actual open-interior transfer. The sole conditional input is the
STATIC ordinary chart, not an actual K/E chart or a paper screen result. -/
theorem handle_crossAt_of_standard {X : Type} [TopologicalSpace X]
    (K : Set X) (E : PairModel K {p | p.val ∈ frontier K} 1 1)
    (hstatic : StandardHandleCrossingTarget) :
    CrossAt (handleLoop K E loopA).trace (handleLoop K E loopB).trace
      (((handleHomeomorph K E).symm (vertex 1 1 (Or.inl le_rfl) none)).val) := by
  let H := handleHomeomorph K E
  let p0 := vertex 1 1 (Or.inl le_rfl) none
  let C : Set K := H.symm '' loopA.trace
  let D : Set K := H.symm '' loopB.trace
  let q : K := H.symm p0
  let F : Model 1 1 → X := fun x => (H.symm x).val
  have htrace (f : ClosedLoop (Model 1 1)) : F '' f.trace = (handleLoop K E f).trace := by
    change F '' range f.map = range (F ∘ f.map)
    exact (range_comp F f.map).symm
  have hC : (Subtype.val : K → X) '' C = (handleLoop K E loopA).trace := by
    change (Subtype.val : K → X) '' (H.symm '' loopA.trace) = _
    rw [image_image]
    exact htrace loopA
  have hD : (Subtype.val : K → X) '' D = (handleLoop K E loopB).trace := by
    change (Subtype.val : K → X) '' (H.symm '' loopB.trace) = _
    rw [image_image]
    exact htrace loopB
  have hCi : (Subtype.val : K → X) '' C ⊆ interior K := by
    rw [hC, handleLoop_trace]
    exact handleCircle_range_interior K E _ loopA_avoids_free_boundary
  have hDi : (Subtype.val : K → X) '' D ⊆ interior K := by
    rw [hD, handleLoop_trace]
    exact handleCircle_range_interior K E _ loopB_avoids_free_boundary
  have hcross : CrossAt C D q := crossAt_openEmbedding H.symm H.symm.isOpenEmbedding
    loopA.trace loopB.trace p0 hstatic
  have hqC : q ∈ C := by
    obtain ⟨e, hq, he, hlocal⟩ := hcross
    exact (hlocal q hq).1.mpr (by rw [he])
  have hqi : q.val ∈ interior K := hCi ⟨q, hqC, rfl⟩
  let U := interior K
  let i : U → K := fun x => ⟨x.val, interior_subset x.property⟩
  have hii : IsEmbedding i := IsEmbedding.of_comp (by fun_prop) continuous_subtype_val
    (show IsEmbedding ((Subtype.val : K → X) ∘ i) from IsEmbedding.subtypeVal)
  have hir : range i = (Subtype.val : K → X) ⁻¹' interior K := by
    ext x
    constructor
    · rintro ⟨u, rfl⟩
      exact u.property
    · intro hx
      exact ⟨⟨x.val, hx⟩, Subtype.ext rfl⟩
  have hio : IsOpenEmbedding i := ⟨hii, hir ▸ isOpen_interior.preimage continuous_subtype_val⟩
  let j : U → X := Subtype.val
  have hjo : IsOpenEmbedding j := isOpen_interior.isOpenEmbedding_subtypeVal
  let qU : U := ⟨q.val, hqi⟩
  have hUcross : CrossAt (i ⁻¹' C) (i ⁻¹' D) qU :=
    crossAt_preimage_openEmbedding i hio C D qU hcross
  have himage (A : Set K) (hAi : (Subtype.val : K → X) '' A ⊆ interior K) :
      j '' (i ⁻¹' A) = (Subtype.val : K → X) '' A := by
    ext x
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨i u, hu, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      refine ⟨⟨a.val, hAi ⟨a, ha, rfl⟩⟩, ?_, rfl⟩
      exact ha
  have hfinal := crossAt_openEmbedding j hjo (i ⁻¹' C) (i ⁻¹' D) qU hUcross
  rw [himage C hCi, himage D hDi, hC, hD] at hfinal
  exact hfinal

/-- Whole original SingleCrossing from the STATIC chart only. The actual
point, actual chart transfer and all global intersection fibers are proved. -/
theorem handle_singleCrossing_of_standard {X : Type} [TopologicalSpace X]
    (K : Set X) (E : PairModel K {p | p.val ∈ frontier K} 1 1)
    (hstatic : StandardHandleCrossingTarget) :
    SingleCrossing (handleLoop K E loopA) (handleLoop K E loopB) := by
  let H := handleHomeomorph K E
  let F : Model 1 1 → X := fun x => (H.symm x).val
  let p0 := vertex 1 1 (Or.inl le_rfl) none
  have hF : Function.Injective F := Subtype.val_injective.comp H.symm.injective
  have htrace (f : ClosedLoop (Model 1 1)) : F '' f.trace = (handleLoop K E f).trace := by
    change F '' range f.map = range (F ∘ f.map)
    exact (range_comp F f.map).symm
  refine ⟨F p0, ?_, handle_crossAt_of_standard K E hstatic⟩
  rw [← htrace loopA, ← htrace loopB, ← image_inter hF, standard_trace_intersection,
    image_singleton]

end WP.V5.Local.ConformalWitness.ActualCrossing
