import Papers.WP.Proof.Geometry.PointedSamplingRepresentative

/-! The disjoint-sum GP infimum and common ambient embeddings of rooted probabilities. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open MeasureTheory Filter Metric Set Function
open scoped Topology ENNReal NNReal

namespace WP.V5.MeasuredGeometry.Sampling

theorem sum_topology (X Y : PolishPointedProbability)
    (m : MetricSpace (X ⊕ Y))
    (hm : CompatibleSumMetric X.toPointedMeasured Y.toPointedMeasured m) :
    m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace =
      (instTopologicalSpaceSum : TopologicalSpace (X ⊕ Y)) := by
  let _ : MetricSpace (X ⊕ Y) := m
  let _ : TopologicalSpace (X ⊕ Y) := m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  have hL : Isometry (Sum.inl : X → X ⊕ Y) := hm.1
  have hR : Isometry (Sum.inr : Y → X ⊕ Y) := hm.2
  apply TopologicalSpace.ext_iff.mpr
  intro S
  constructor
  · exact fun h => isOpen_sum_iff.mpr ⟨h.preimage hL.continuous,h.preimage hR.continuous⟩
  · intro h
    obtain ⟨hl,hr⟩ := isOpen_sum_iff.mp h
    have hs : Sᶜ = (Sum.inl : X → X ⊕ Y) '' (Sum.inl ⁻¹' Sᶜ) ∪
        (Sum.inr : Y → X ⊕ Y) '' (Sum.inr ⁻¹' Sᶜ) := by
      ext x
      cases x <;> simp
    apply isClosed_compl_iff.mp
    rw [hs]
    exact (hL.isClosedEmbedding.isClosedMap _ hl.isClosed_compl).union
      (hR.isClosedEmbedding.isClosedMap _ hr.isClosed_compl)

theorem sum_cost {Z : Type} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (X Y : PolishPointedProbability) (m : MetricSpace (X ⊕ Y))
    (hm : CompatibleSumMetric X.toPointedMeasured Y.toPointedMeasured m)
    (j : X ⊕ Y → Z) (hj : letI := m; Isometry j) :
    commonAmbientGPCost X.toPointedMeasured Y.toPointedMeasured m =
      dist (j (Sum.inl X.root)) (j (Sum.inr Y.root)) +
        levyProkhorovDist (X.measure.map (j ∘ Sum.inl)) (Y.measure.map (j ∘ Sum.inr)) := by
  let _ : MetricSpace (X ⊕ Y) := m
  let _ : UniformSpace (X ⊕ Y) := m.toPseudoMetricSpace.toUniformSpace
  let _ : TopologicalSpace (X ⊕ Y) := m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  let _ : MeasurableSpace (X ⊕ Y) := @borel (X ⊕ Y) instTopologicalSpaceSum
  let _ : BorelSpace (X ⊕ Y) :=
    ⟨congrArg (fun t => @borel (X ⊕ Y) t) (sum_topology X Y m hm).symm⟩
  have hL : Isometry (Sum.inl : X → X ⊕ Y) := hm.1
  have hR : Isometry (Sum.inr : Y → X ⊕ Y) := hm.2
  let _ : CompleteSpace (X ⊕ Y) := by
    apply completeSpace_of_isComplete_univ
    have hu : range (Sum.inl : X → X ⊕ Y) ∪ range (Sum.inr : Y → X ⊕ Y) = univ := by
      ext x
      cases x <;> simp
    rw [← hu]
    exact hL.isUniformInducing.isComplete_range.union hR.isUniformInducing.isComplete_range
  have hi : Isometry j := hj
  have he := hi.isClosedEmbedding.measurableEmbedding
  rw [hi.dist_eq, ← Measure.map_map he.measurable hL.continuous.measurable,
    ← Measure.map_map he.measurable hR.continuous.measurable,
    levyProkhorovDist_map_isometry_eq j hi he]
  rfl

theorem gp_le_ambient {Z : Type} [MetricSpace Z] [CompleteSpace Z]
    [MeasurableSpace Z] [BorelSpace Z] (X Y : PolishPointedProbability)
    (f : X → Z) (g : Y → Z) (hf : Isometry f) (hg : Isometry g) :
    compactGP X.toPointedMeasured Y.toPointedMeasured ≤
      dist (f X.root) (g Y.root) + levyProkhorovDist (X.measure.map f) (Y.measure.map g) := by
  apply le_of_forall_pos_le_add
  intro ε hε
  let δ := ε / 2
  have hδ : 0 < δ := half_pos hε
  let _ : Nonempty Z := ⟨f X.root⟩
  let m := glueMetricApprox (id : Z → Z) id δ hδ (fun x y => by simp [hδ.le])
  let _ : MetricSpace (Z ⊕ Z) := m
  let _ : TopologicalSpace (Z ⊕ Z) := m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  let _ : MeasurableSpace (Z ⊕ Z) := borel _
  let _ : BorelSpace (Z ⊕ Z) := ⟨rfl⟩
  let l : Z → Z ⊕ Z := Sum.inl
  let r : Z → Z ⊕ Z := Sum.inr
  have hl : Isometry l := Isometry.of_dist_eq fun _ _ => rfl
  have hr : Isometry r := Isometry.of_dist_eq fun _ _ => rfl
  have hp (z : Z) : dist (l z) (r z) = δ := glueDist_glued_points id id δ z
  let j : X ⊕ Y → Z ⊕ Z := Sum.map f g
  have hj : Injective j := Sum.map_injective.mpr ⟨hf.injective,hg.injective⟩
  let M := MetricSpace.induced j hj m
  let _ : MetricSpace (X ⊕ Y) := M
  have hM : CompatibleSumMetric X.toPointedMeasured Y.toPointedMeasured M := by
    constructor <;> apply Isometry.of_dist_eq
    · exact (hl.comp hf).dist_eq
    · exact (hr.comp hg).dist_eq
  have hJ : Isometry j := Isometry.of_dist_eq fun _ _ => rfl
  have hgp : compactGP X.toPointedMeasured Y.toPointedMeasured ≤
      commonAmbientGPCost X.toPointedMeasured Y.toPointedMeasured M := by
    apply csInf_le
    · refine ⟨0,?_⟩
      rintro _ ⟨m',_,rfl⟩
      unfold commonAmbientGPCost
      exact add_nonneg dist_nonneg ENNReal.toReal_nonneg
    · exact ⟨M,hM,rfl⟩
  apply hgp.trans
  rw [sum_cost X Y M hM j hJ]
  change dist (l (f X.root)) (r (g Y.root)) +
    levyProkhorovDist (X.measure.map (l ∘ f)) (Y.measure.map (r ∘ g)) ≤ _
  have hroot := dist_triangle (l (f X.root)) (l (g Y.root)) (r (g Y.root))
  rw [hl.dist_eq,hp] at hroot
  have hμ : levyProkhorovDist (X.measure.map (l ∘ f)) (Y.measure.map (l ∘ g)) =
      levyProkhorovDist (X.measure.map f) (Y.measure.map g) := by
    rw [← Measure.map_map hl.continuous.measurable hf.continuous.measurable,
        ← Measure.map_map hl.continuous.measurable hg.continuous.measurable]
    exact levyProkhorovDist_map_isometry_eq l hl hl.isClosedEmbedding.measurableEmbedding _ _
  have hν := levyProkhorovDist_le_of_same_measure_pairing Y.measure (l ∘ g) (r ∘ g)
    (hl.comp hg).continuous.measurable (hr.comp hg).continuous.measurable δ hδ.le
    (fun y => (hp (g y)).le)
  have htri := levyProkhorovDist_triangle (X.measure.map (l ∘ f)) (Y.measure.map (l ∘ g))
    (Y.measure.map (r ∘ g))
  dsimp only [δ] at hroot hν
  linarith only [htri,hν,hμ,hroot]

end WP.V5.MeasuredGeometry.Sampling
