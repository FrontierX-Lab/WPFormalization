import Papers.WP.Proof.Geometry.CompactGHPMetric.Transport

/-! A common ambient space can realize the original disjoint-sum
GHP infimum even when the two isometric images overlap. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric MeasureTheory
open scoped ENNReal

namespace WP.V5.MeasuredGeometry.PolishConstruction

/-- The original compact GHP infimum is bounded by the full cost of any
pair of isometric embeddings into a common complete Borel metric space. -/
theorem compactGHP_le_ambient_cost {Z : Type*} [MetricSpace Z] [CompleteSpace Z]
    [MeasurableSpace Z] [BorelSpace Z]
    (X Y : CompactPointedMeasured) (f : X → Z) (g : Y → Z) (hf : Isometry f) (hg : Isometry g) :
    compactGHP X.toPointedMeasured Y.toPointedMeasured ≤ ambientCompactGHPCost X Y f g := by
  apply le_of_forall_pos_le_add
  intro ε hε
  let δ := ε / 3
  have hδ : 0 < δ := div_pos hε (by norm_num)
  let : Nonempty Z := ⟨f X.root⟩
  let m : MetricSpace (Z ⊕ Z) := glueMetricApprox (id : Z → Z) id δ hδ (by
    intro x y
    simp [hδ.le])
  let : MetricSpace (Z ⊕ Z) := m
  let : TopologicalSpace (Z ⊕ Z) := m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  let : MeasurableSpace (Z ⊕ Z) := borel _
  let : BorelSpace (Z ⊕ Z) := ⟨rfl⟩
  let l : Z → Z ⊕ Z := Sum.inl
  let r : Z → Z ⊕ Z := Sum.inr
  have hl : Isometry l := Isometry.of_dist_eq fun _ _ => rfl
  have hr : Isometry r := Isometry.of_dist_eq fun _ _ => rfl
  have hpair (z : Z) : dist (l z) (r z) = δ := glueDist_glued_points id id δ z
  let j : X ⊕ Y → Z ⊕ Z := Sum.map f g
  have hj : Function.Injective j := Sum.map_injective.mpr ⟨hf.injective, hg.injective⟩
  let M : MetricSpace (X ⊕ Y) := MetricSpace.induced j hj m
  let : MetricSpace (X ⊕ Y) := M
  have hM : CompatibleSumMetric X.toPointedMeasured Y.toPointedMeasured M := by
    constructor <;> apply Isometry.of_dist_eq
    · exact (hl.comp hf).dist_eq
    · exact (hr.comp hg).dist_eq
  have hJ : Isometry j := Isometry.of_dist_eq fun _ _ => rfl
  have hAmbient := common_ambient_cost_eq_of_isometry X Y M hM j hJ
  have hInf := csInf_le (CompactMeasuredComparison.ghp_cost_set_bddBelow X Y)
    (show commonAmbientGHPCost X.toPointedMeasured Y.toPointedMeasured M ∈ _ from ⟨M,hM,rfl⟩)
  apply hInf.trans
  rw [hAmbient]
  change ambientCompactGHPCost X Y (l ∘ f) (r ∘ g) ≤ ambientCompactGHPCost X Y f g + ε
  have hRoot : dist (l (f X.root)) (r (g Y.root)) ≤ dist (f X.root) (g Y.root) + δ := by
    calc
      _ ≤ dist (l (f X.root)) (l (g Y.root)) + dist (l (g Y.root)) (r (g Y.root)) :=
        dist_triangle _ _ _
      _ = _ := by rw [hl.dist_eq, hpair]
  have hH₀ : hausdorffDist (range (l ∘ f)) (range (l ∘ g)) =
      hausdorffDist (range f) (range g) := by
    rw [range_comp, range_comp, hausdorffDist_image hl]
  have hH₁ : hausdorffDist (range (l ∘ g)) (range (r ∘ g)) ≤ δ := by
    apply hausdorffDist_le_of_mem_dist hδ.le
    · rintro _ ⟨y, rfl⟩
      exact ⟨r (g y), mem_range_self y, (hpair (g y)).le⟩
    · rintro _ ⟨y, rfl⟩
      refine ⟨l (g y), mem_range_self y, ?_⟩
      change dist (r (g y)) (l (g y)) ≤ δ
      rw [dist_comm, hpair]
  have hH := hausdorffDist_triangle (u := range (r ∘ g))
    (hausdorffEDist_ne_top_of_nonempty_of_bounded
      ⟨l (f X.root), mem_range_self X.root⟩ ⟨l (g Y.root), mem_range_self Y.root⟩
      (isCompact_range (hl.comp hf).continuous).isBounded
      (isCompact_range (hl.comp hg).continuous).isBounded)
  have hMuL : X.measure.map (l ∘ f) = (X.measure.map f).map l :=
    (Measure.map_map hl.continuous.measurable hf.continuous.measurable).symm
  have hNuL : Y.measure.map (l ∘ g) = (Y.measure.map g).map l :=
    (Measure.map_map hl.continuous.measurable hg.continuous.measurable).symm
  have hLP₀ : levyProkhorovDist (X.measure.map (l ∘ f)) (Y.measure.map (l ∘ g)) =
      levyProkhorovDist (X.measure.map f) (Y.measure.map g) := by
    rw [hMuL, hNuL]
    exact levyProkhorovDist_map_isometry_eq l hl hl.isClosedEmbedding.measurableEmbedding _ _
  have hLP₁ := levyProkhorovDist_le_of_same_measure_pairing Y.measure (l ∘ g) (r ∘ g)
    (hl.comp hg).continuous.measurable (hr.comp hg).continuous.measurable δ hδ.le
    (fun y => (hpair (g y)).le)
  have hLP := levyProkhorovDist_triangle (X.measure.map (l ∘ f)) (Y.measure.map (l ∘ g))
    (Y.measure.map (r ∘ g))
  unfold ambientCompactGHPCost
  dsimp only [Function.comp_apply]
  dsimp only [δ] at hRoot hH₁ hLP₁
  linarith

end WP.V5.MeasuredGeometry.PolishConstruction
