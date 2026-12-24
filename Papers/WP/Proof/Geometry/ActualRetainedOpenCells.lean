import Papers.WP.Proof.Geometry.ActualTruncatedZeroSkeleton
import Papers.WP.Proof.Geometry.ActualBoundaryArcFibers
import Papers.WP.Proof.Geometry.ActualPolygonCountArea

noncomputable section
open scoped UpperHalfPlane MatrixGroups Pointwise Topology
open Set Metric unitInterval
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicModel
open WP.Geometry.HyperbolicCusps WP.Geometry.RetainedSides WP.Topology.CyclicArcCircle

namespace WP.Geometry.HyperbolicDirichlet

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
variable (o : ℍ) (F : Finset Γ) (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F)
variable (P : ActualIdealIndex Γ o F hD → SL(2, ℝ)) (q : ActualIdealIndex Γ o F hD → ℝ)
variable (δ : ℝ) (hq : ∀ i, q i ≠ 0) (hδ : 0 < δ) (hf : OrbitSurface.area Γ univ ≠ ⊤)
variable (hpole : ∀ i : ActualIdealIndex Γ o F hD, orderedDirichletVertex Γ o F hD i =
  kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (P i)) Complex.I)
variable (hhigh : ∀ i : ActualIdealIndex Γ o F hD,
  actualIdealStripThreshold Γ hf o F hD i (P i) (hpole i) < actualHorocycleHeight (q i) δ)
variable (havoid : ∀ i : ActualIdealIndex Γ o F hD,
  Disjoint (actualClosedCuspCap (P i) (actualHorocycleHeight (q i) δ))
    (actualIdealForbidden Γ o F hD i))
variable (hdisj : Pairwise (fun i k : ActualIdealIndex Γ o F hD => Disjoint
  (actualClosedCuspCap (P i) (actualHorocycleHeight (q i) δ))
  (actualClosedCuspCap (P k) (actualHorocycleHeight (q k) δ))))
variable (hcut : actualTruncatedCell Γ o δ = dirichletCell Γ o \
  ⋃ i : ActualIdealIndex Γ o F hD,
    {z : ℍ | actualHorocycleHeight (q i) δ < ((P i)⁻¹ • z).im})



include hf hpole hhigh havoid hdisj hcut in
theorem retainedArc_mem_actualSide (j : Fin (dirichletVertices Γ o F).card) (t : I) :
    retainedSideArc Γ o F hD P q δ hq hδ hf j t ∈ actualRetainedSide Γ o F hD δ j := by
  rw [← range_retainedSideArc Γ o F hD P q δ hq hδ hf hpole hhigh havoid hdisj hcut]
  exact ⟨t, rfl⟩

include hf hpole hhigh havoid hdisj hcut in
/-- A true open retained parameter is on the original open side, including mixed endpoints. -/
theorem retainedArc_open_originalSide (j : Fin (dirichletVertices Γ o F).card) (t : I)
    (ht0 : 0 < (t : ℝ)) (ht1 : (t : ℝ) < 1) :
    klein (retainedSideArc Γ o F hD P q δ hq hδ hf j t) ∈ openSegment ℝ
      (orderedDirichletVertex Γ o F hD j)
      (orderedDirichletVertex Γ o F hD (finRotate (dirichletVertices Γ o F).card j)) := by
  apply mem_openSegment_of_ne_left_right _ _
    (retainedArc_mem_actualSide Γ o F hD P q δ hq hδ hf hpole hhigh havoid hdisj hcut j t).1
  · intro he
    have ht := (retainedArc_original_start_parameter Γ o F hD P q δ hq hδ hf
      hpole hhigh havoid hdisj j t he.symm).1
    have hh := congrArg Subtype.val ht
    exact (ne_of_gt ht0 hh).elim
  · intro he
    have ht := (retainedArc_original_finish_parameter Γ o F hD P q δ hq hδ hf
      hpole hhigh havoid hdisj j t he.symm).1
    have hh := congrArg Subtype.val ht
    exact (ne_of_lt ht1 hh).elim

include hf hpole hhigh havoid hdisj hcut in
/-- An open-side orbit representative cannot become an original finite vertex. -/
theorem retainedArc_projection_no_original_vertex
    (j : Fin (dirichletVertices Γ o F).card) (t : I)
    (ht0 : 0 < (t : ℝ)) (ht1 : (t : ℝ) < 1) (w : ℍ)
    (hw : w ∈ dirichletCell Γ o)
    (he : OrbitSurface.projection Γ (retainedSideArc Γ o F hD P q δ hq hδ hf j t) =
      OrbitSurface.projection Γ w) : klein w ∉ dirichletVertices Γ o F := by
  intro hv
  exact finite_vertex_projection_ne_open_side Γ hf o F hD w hw hv j _
    (retainedArc_open_originalSide Γ o F hD P q δ hq hδ hf
      hpole hhigh havoid hdisj hcut j t ht0 ht1) he.symm

include hf hpole hhigh havoid hdisj hcut in
/-- Actual closed/open retained projection coincidence forces the original side pair class. -/
theorem retainedArc_projection_side_cases (i j : Fin (dirichletVertices Γ o F).card)
    (s t : I) (ht0 : 0 < (t : ℝ)) (ht1 : (t : ℝ) < 1)
    (he : OrbitSurface.projection Γ (retainedSideArc Γ o F hD P q δ hq hδ hf i s) =
      OrbitSurface.projection Γ (retainedSideArc Γ o F hD P q δ hq hδ hf j t)) :
    i = j ∨ i = actualEdgePairing Γ hf o F hD j := by
  let w := retainedSideArc Γ o F hD P q δ hq hδ hf i s
  let z := retainedSideArc Γ o F hD P q δ hq hδ hf j t
  have hw := retainedArc_mem_actualSide Γ o F hD P q δ hq hδ hf
    hpole hhigh havoid hdisj hcut i s
  have hopen := retainedArc_open_originalSide Γ o F hD P q δ hq hδ hf
    hpole hhigh havoid hdisj hcut j t ht0 ht1
  have hcases := (open_side_projection_eq_iff Γ hf o F hD j z hopen w hw.2.1).mp he.symm
  rcases hcases with hh | hh
  · left
    by_contra hn
    have hwi := hw.1
    change klein w ∈ actualCyclicEdge Γ o F hD i at hwi
    rw [hh] at hwi
    exact open_cyclic_side_avoids_other_side Γ o F hD hf j i (Ne.symm hn) _ hopen hwi
  · right
    have hp : klein w ∈ actualCyclicEdge Γ o F hD (actualEdgePairing Γ hf o F hD j) :=
      hh ▸ cyclicSide_inverse_label_mem Γ hf o F hD j z
        (openSegment_subset_segment _ _ _ hopen)
    have hnv := retainedArc_projection_no_original_vertex Γ o F hD P q δ hq hδ hf
      hpole hhigh havoid hdisj hcut j t ht0 ht1 w hw.2.1 he.symm
    have hop : klein w ∈ openSegment ℝ
        (orderedDirichletVertex Γ o F hD (actualEdgePairing Γ hf o F hD j))
        (orderedDirichletVertex Γ o F hD
          (finRotate (dirichletVertices Γ o F).card (actualEdgePairing Γ hf o F hD j))) := by
      apply mem_openSegment_of_ne_left_right _ _ hp
      · intro h
        exact hnv (h ▸ (dirichletVertexEnumeration Γ o F hD _).2)
      · intro h
        exact hnv (h ▸ (dirichletVertexEnumeration Γ o F hD _).2)
    by_contra hn
    exact open_cyclic_side_avoids_other_side Γ o F hD hf _ i (Ne.symm hn) _ hop hw.1

include hf hpole hhigh havoid hdisj hcut in
/-- Projection on one retained arc has no nontrivial fiber over its open parameters. -/
theorem retainedArc_projection_same_side_open (j : Fin (dirichletVertices Γ o F).card)
    (s t : I) (ht0 : 0 < (t : ℝ)) (ht1 : (t : ℝ) < 1)
    (he : OrbitSurface.projection Γ (retainedSideArc Γ o F hD P q δ hq hδ hf j s) =
      OrbitSurface.projection Γ (retainedSideArc Γ o F hD P q δ hq hδ hf j t)) : s = t := by
  have hw := retainedArc_mem_actualSide Γ o F hD P q δ hq hδ hf
    hpole hhigh havoid hdisj hcut j s
  have hopen := retainedArc_open_originalSide Γ o F hD P q δ hq hδ hf
    hpole hhigh havoid hdisj hcut j t ht0 ht1
  have hc := (open_side_projection_eq_iff Γ hf o F hD j _ hopen _ hw.2.1).mp he.symm
  rcases hc with hc | hc
  · exact injective_retainedSideArc Γ o F hD P q δ hq hδ hf hpole hhigh havoid hdisj j hc
  · have hp := retainedArc_projection_no_original_vertex Γ o F hD P q δ hq hδ hf
      hpole hhigh havoid hdisj hcut j t ht0 ht1 _ hw.2.1 he.symm
    have hs : klein (retainedSideArc Γ o F hD P q δ hq hδ hf j s) ∈
        actualCyclicEdge Γ o F hD (actualEdgePairing Γ hf o F hD j) := by
      rw [hc]
      exact cyclicSide_inverse_label_mem Γ hf o F hD j _
        (openSegment_subset_segment _ _ _ hopen)
    have hop : klein (retainedSideArc Γ o F hD P q δ hq hδ hf j s) ∈ openSegment ℝ
        (orderedDirichletVertex Γ o F hD j)
        (orderedDirichletVertex Γ o F hD (finRotate (dirichletVertices Γ o F).card j)) := by
      apply mem_openSegment_of_ne_left_right _ _ hw.1
      · intro h
        exact hp (h ▸ (dirichletVertexEnumeration Γ o F hD _).2)
      · intro h
        exact hp (h ▸ (dirichletVertexEnumeration Γ o F hD _).2)
    exact (open_cyclic_side_avoids_other_side Γ o F hD hf j _
      (Ne.symm (actualEdgePairing_ne_self Γ hf o F hD j)) _ hop hs).elim

/-- A representative of the ACTUAL original fixed-point-free side-pair quotient. -/
def actualEdgeRepresentative (c : actualUnorientedEdgeClasses Γ hf o F hD) :
    Fin (dirichletVertices Γ o F).card := c.out

@[simp] theorem actualEdgeRepresentative_class (c : actualUnorientedEdgeClasses Γ hf o F hD) :
    actualUnorientedEdgeClass Γ hf o F hD (actualEdgeRepresentative Γ o F hD hf c) = c :=
  Quotient.out_eq c

/-- A genuine retained native projection, indexed once per original unoriented pair. -/
def actualProjectedRetainedArc (c : actualUnorientedEdgeClasses Γ hf o F hD) (t : I) :
    OrbitSurface Γ := OrbitSurface.projection Γ
      (retainedSideArc Γ o F hD P q δ hq hδ hf (actualEdgeRepresentative Γ o F hD hf c) t)

theorem continuous_actualProjectedRetainedArc (c : actualUnorientedEdgeClasses Γ hf o F hD) :
    Continuous (actualProjectedRetainedArc Γ o F hD P q δ hq hδ hf c) :=
  (OrbitSurface.continuous_projection Γ).comp (continuous_retainedSideArc _ _ _ _ _ _ _ _ _ _ _)

include hf hpole hhigh havoid hdisj hcut in
theorem actualProjectedRetainedArc_fibers (c d : actualUnorientedEdgeClasses Γ hf o F hD)
    (s t : I) (ht0 : 0 < (t : ℝ)) (ht1 : (t : ℝ) < 1)
    (he : actualProjectedRetainedArc Γ o F hD P q δ hq hδ hf c s =
      actualProjectedRetainedArc Γ o F hD P q δ hq hδ hf d t) : c = d ∧ s = t := by
  have hc := retainedArc_projection_side_cases Γ o F hD P q δ hq hδ hf
    hpole hhigh havoid hdisj hcut _ _ s t ht0 ht1 he
  have hcd : c = d := by
    rw [← actualEdgeRepresentative_class Γ o F hD hf c,
      ← actualEdgeRepresentative_class Γ o F hD hf d]
    rcases hc with hc | hc
    · rw [hc]
    · exact ((actualUnorientedEdgeClass_eq_iff Γ hf o F hD _ _).mpr (Or.inr hc.symm)).symm
  subst d
  exact ⟨rfl, retainedArc_projection_same_side_open Γ o F hD P q δ hq hδ hf
    hpole hhigh havoid hdisj hcut _ s t ht0 ht1 he⟩

include hf hpole hhigh havoid hdisj hcut in
/-- Both original directed sides are covered by the selected original native projected arc. -/
theorem projectedRetainedArc_covers_side (j : Fin (dirichletVertices Γ o F).card)
    (z : ℍ) (hz : z ∈ actualRetainedSide Γ o F hD δ j) :
    OrbitSurface.projection Γ z ∈ range (actualProjectedRetainedArc Γ o F hD P q δ hq hδ hf
      (actualUnorientedEdgeClass Γ hf o F hD j)) := by
  let c := actualUnorientedEdgeClass Γ hf o F hD j
  let r := actualEdgeRepresentative Γ o F hD hf c
  have hc : actualUnorientedEdgeClass Γ hf o F hD j =
      actualUnorientedEdgeClass Γ hf o F hD r := (actualEdgeRepresentative_class Γ o F hD hf c).symm
  rcases (actualUnorientedEdgeClass_eq_iff Γ hf o F hD j r).mp hc with hr | hr
  · have hz' : z ∈ range (retainedSideArc Γ o F hD P q δ hq hδ hf r) := by
      rw [range_retainedSideArc Γ o F hD P q δ hq hδ hf hpole hhigh havoid hdisj hcut, ← hr]
      exact hz
    obtain ⟨t, ht⟩ := hz'
    exact ⟨t, congrArg (OrbitSurface.projection Γ) ht⟩
  · have hz' := retainedSide_inverse_label_mem Γ hf o F hD δ j z hz
    rw [hr, ← range_retainedSideArc Γ o F hD P q δ hq hδ hf
      hpole hhigh havoid hdisj hcut r] at hz'
    obtain ⟨t, ht⟩ := hz'
    exact ⟨t, (congrArg (OrbitSurface.projection Γ) ht).trans (OrbitSurface.projection_smul Γ _ z)⟩

include hf hpole hhigh havoid hdisj hcut in
/-- The FULL original-D orbit fiber over a true cutpoint consists of actual cutpoints. -/
theorem originalD_cutpoint_projection_fiber (a : ActualIdealIndex Γ o F hD × Bool)
    (w : ℍ) (hw : w ∈ dirichletCell Γ o)
    (he : OrbitSurface.projection Γ (actualTruncationCutPoint Γ o F hD P q δ hq hδ hf a) =
      OrbitSurface.projection Γ w) :
    ∃ b, w = actualTruncationCutPoint Γ o F hD P q δ hq hδ hf b := by
  let i := actualCutRepresentative Γ o F hD hf a
  have hleft := actualCutPoint_projection_representative Γ o F hD P q δ hq hδ hf
    hpole hhigh havoid hdisj hcut a
  have hp : OrbitSurface.projection Γ
      (actualTruncationCutPoint Γ o F hD P q δ hq hδ hf (i, true)) = OrbitSurface.projection Γ w :=
    hleft.symm.trans he
  have hclass := (open_side_projection_eq_iff Γ hf o F hD i _
    (actualCutPoint_left_open_edge Γ o F hD P q δ hq hδ hf hpole hhigh havoid i) w hw).mp hp
  rcases hclass with h | h
  · exact ⟨(i, true), h⟩
  · exact ⟨(actualIdealNext Γ o F hD hf i, false), h.trans
      (actual_left_cut_pairing Γ o F hD P q δ hq hδ hf hpole hhigh havoid hdisj hcut i)⟩

include hf hpole hhigh havoid hdisj hcut in
/-- No true open retained point projects to any of the ACTUAL finite/cut zero cells. -/
theorem retainedArc_open_avoids_zero (j : Fin (dirichletVertices Γ o F).card) (t : I)
    (ht0 : 0 < (t : ℝ)) (ht1 : (t : ℝ) < 1) :
    OrbitSurface.projection Γ (retainedSideArc Γ o F hD P q δ hq hδ hf j t) ∉
      actualTruncatedZeroSkeleton Γ o F hD P q δ hq hδ hf := by
  classical
  intro hz
  rcases Finset.mem_union.mp hz with hz | hz
  · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hz
    exact finite_vertex_projection_ne_open_side Γ hf o F hD _
      (actualFiniteCornerPoint_mem_cell Γ o F hD hf i)
      (by rw [klein_actualFiniteCornerPoint]; exact (dirichletVertexEnumeration Γ o F hD i).2)
      j _ (retainedArc_open_originalSide Γ o F hD P q δ hq hδ hf
        hpole hhigh havoid hdisj hcut j t ht0 ht1) hi
  · obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hz
    have hw := retainedArc_mem_actualSide Γ o F hD P q δ hq hδ hf
      hpole hhigh havoid hdisj hcut j t
    obtain ⟨b, hb⟩ := originalD_cutpoint_projection_fiber Γ o F hD P q δ hq hδ hf
      hpole hhigh havoid hdisj hcut a _ hw.2.1 ha
    obtain ⟨u, hu⟩ := actualCutPoint_mem_corner_arc Γ o F hD P q δ hq hδ hf b
    have hfib := actualBoundaryArc_side_horocycle_fiber Γ o F hD P q δ hq hδ hf
      hpole hhigh havoid hdisj hcut j b.1 t u (hb.trans hu.symm)
    rcases hfib with h | h | h
    · cases h
    · have hh := congrArg Subtype.val h.1
      exact (ne_of_lt ht1 hh).elim
    · have hh := congrArg Subtype.val h.1
      exact (ne_of_gt ht0 hh).elim

/-- The true native start projects to the same actual finite/cut skeleton. -/
theorem retainedStart_projection_mem_zero (j : Fin (dirichletVertices Γ o F).card) :
    OrbitSurface.projection Γ (retainedSideStartPoint Γ o F hD P q δ hq hδ hf j) ∈
      actualTruncatedZeroSkeleton Γ o F hD P q δ hq hδ hf := by
  classical
  by_cases hj : ‖orderedDirichletVertex Γ o F hD j‖ = 1
  · apply Finset.mem_union_right
    exact Finset.mem_image.mpr ⟨(⟨j, hj⟩, true), Finset.mem_univ _, rfl⟩
  · apply Finset.mem_union_left
    have hk : ‖orderedDirichletVertex Γ o F hD j‖ < 1 :=
      (dirichletVertices_norm_le_one Γ hf o F hD _
        (dirichletVertexEnumeration Γ o F hD j).2).lt_of_ne hj
    exact Finset.mem_image.mpr ⟨⟨j, hk⟩, Finset.mem_univ _,
      congrArg (OrbitSurface.projection Γ)
        (actualFiniteCornerPoint_eq_start Γ o F hD P q δ hq hδ hf ⟨j, hk⟩)⟩

include hf hpole hhigh havoid hdisj hcut in
theorem retainedFinish_projection_mem_zero (j : Fin (dirichletVertices Γ o F).card) :
    OrbitSurface.projection Γ (retainedSideFinishPoint Γ o F hD P q δ hq hδ hf j) ∈
      actualTruncatedZeroSkeleton Γ o F hD P q δ hq hδ hf := by
  have he := congrArg (OrbitSurface.projection Γ)
    (actual_retained_named_endpoints_reverse Γ o F hD P q δ hq hδ hf
      hpole hhigh havoid hdisj hcut j).2
  rw [OrbitSurface.projection_smul] at he
  rw [he]
  exact retainedStart_projection_mem_zero Γ o F hD P q δ hq hδ hf
    _

/-- Every ACTUAL zero-skeleton value is an actual retained native endpoint projection. -/
theorem projectedZero_represented_by_side_endpoints (p : OrbitSurface Γ)
    (hp : p ∈ actualTruncatedZeroSkeleton Γ o F hD P q δ hq hδ hf) :
    ∃ (j : Fin (dirichletVertices Γ o F).card) (t : I), (t = 0 ∨ t = 1) ∧
      OrbitSurface.projection Γ (retainedSideArc Γ o F hD P q δ hq hδ hf j t) = p := by
  classical
  rcases Finset.mem_union.mp hp with hp | hp
  · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hp
    refine ⟨i, 0, Or.inl rfl, ?_⟩
    erw [retainedSideArc_zero]
    rw [← actualFiniteCornerPoint_eq_start Γ o F hD P q δ hq hδ hf i]
    exact hi
  · obtain ⟨⟨i, b⟩, _, hi⟩ := Finset.mem_image.mp hp
    cases b
    · refine ⟨(finRotate (dirichletVertices Γ o F).card).symm i, 1, Or.inr rfl, ?_⟩
      erw [retainedSideArc_one]
      exact hi
    · refine ⟨i, 0, Or.inl rfl, ?_⟩
      erw [retainedSideArc_zero]
      exact hi

end WP.Geometry.HyperbolicDirichlet
