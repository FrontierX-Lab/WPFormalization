import Papers.WP.Proof.Geometry.CompactGHPMetric.Transport
import Papers.WP.Proof.Geometry.CompactGHPMetric.RadialMargin

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric MeasureTheory Filter
open scoped Topology ENNReal NNReal

namespace WP.V5.MeasuredGeometry

private theorem levyProkhorovDist_add_measure_le {V : Type*}
    [MetricSpace V] [MeasurableSpace V] [BorelSpace V]
    (μ ν : Measure V) [IsFiniteMeasure ν] : levyProkhorovDist (μ + ν) μ ≤ (ν univ).toReal := by
  apply ENNReal.toReal_mono (measure_ne_top ν _)
  apply levyProkhorovEDist_le_of_forall
  intro ε S hε hεt _
  have hεp : 0 < ε.toReal := ENNReal.toReal_pos hε.bot_lt.ne' hεt.ne
  have hSub : S ⊆ thickening ε.toReal S := fun x hx =>
    mem_thickening_iff.mpr ⟨x,hx,by simpa using hεp⟩
  simp only [Measure.add_apply]
  exact ⟨add_le_add (measure_mono hSub) ((measure_mono (subset_univ _)).trans hε.le),
    (measure_mono hSub).trans (le_add_right (le_add_right le_rfl))⟩

/-- The entire nested ball comparison uses the ambient distance and the
actual restricted masses. The sole additional mass is the annular shell. -/
theorem compact_ghp_nested_closedBall_le (X : ProperPointedMeasured) {s r : ℝ≥0} (hrs : r ≤ s)
    (η : ℝ) (hη : 0 ≤ η)
    (hNear : ∀ x ∈ closedBall X.root (s : ℝ), ∃ y ∈ closedBall X.root (r : ℝ), dist x y ≤ η) :
    compactGHP (X.closedBall s).toPointedMeasured (X.closedBall r).toPointedMeasured ≤
      η + (X.measure (closedBall X.root (s : ℝ) \ closedBall X.root (r : ℝ))).toReal := by
  apply le_of_forall_pos_le_add
  intro ε hε
  let δ := ε / 3
  have hδ : 0 < δ := div_pos hε (by norm_num)
  let _ : Nonempty X := ⟨X.root⟩
  let V := X ⊕ X
  let m : MetricSpace V := Metric.glueMetricApprox (id : X → X) id δ hδ (by simp [hδ.le])
  let _ : MetricSpace V := m
  let _ : TopologicalSpace V := m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  let _ : MeasurableSpace V := borel V
  let _ : BorelSpace V := ⟨rfl⟩
  let l : X → V := Sum.inl
  let t : X → V := Sum.inr
  have hl : Isometry l := Isometry.of_dist_eq fun _ _ => rfl
  have ht : Isometry t := Isometry.of_dist_eq fun _ _ => rfl
  have hCross (x y : X) : dist (l x) (t y) ≤ dist x y + δ := by
    change (⨅ p : X, dist x (id p) + dist y (id p)) + δ ≤ _
    gcongr
    have hb : BddBelow (range (fun p : X => dist x (id p) + dist y (id p))) :=
      ⟨0,forall_mem_range.mpr fun _ => by positivity⟩
    exact (ciInf_le hb x).trans_eq (by simp [dist_comm])
  have hPair (x : X) : dist (l x) (t x) = δ := Metric.glueDist_glued_points id id δ x
  let A := X.closedBall s
  let B := X.closedBall r
  let f₀ : A → X := Subtype.val
  let g₀ : B → X := Subtype.val
  have hf₀ : Isometry f₀ := Isometry.of_dist_eq fun _ _ => rfl
  have hg₀ : Isometry g₀ := Isometry.of_dist_eq fun _ _ => rfl
  let f : A → V := l ∘ f₀
  let g : B → V := t ∘ g₀
  have hf : Isometry f := hl.comp hf₀
  have hg : Isometry g := ht.comp hg₀
  let j : A ⊕ B → V := Sum.map f₀ g₀
  have hj : Function.Injective j := Sum.map_injective.mpr ⟨hf₀.injective,hg₀.injective⟩
  let m' : MetricSpace (A ⊕ B) := MetricSpace.induced j hj m
  let _ : MetricSpace (A ⊕ B) := m'
  have hJ : Isometry j := Isometry.of_dist_eq fun _ _ => rfl
  have hm' : CompatibleSumMetric A.toPointedMeasured B.toPointedMeasured m' := by
    constructor <;> apply Isometry.of_dist_eq
    · exact hf.dist_eq
    · exact hg.dist_eq
  have hCost := common_ambient_cost_eq_of_isometry A B m' hm' j hJ
  change commonAmbientGHPCost A.toPointedMeasured B.toPointedMeasured m' = ambientCompactGHPCost A B f g at hCost
  have hRoot : dist (f A.root) (g B.root) = δ := hPair X.root
  have hH : hausdorffDist (range f) (range g) ≤ η + δ := by
    apply hausdorffDist_le_of_mem_dist (add_nonneg hη hδ.le)
    · rintro _ ⟨x,rfl⟩
      obtain ⟨y,hy,hxy⟩ := hNear x.val x.property
      exact ⟨g ⟨y,hy⟩,mem_range_self _,(hCross x.val y).trans (add_le_add hxy le_rfl)⟩
    · rintro _ ⟨y,rfl⟩
      let x : A := ⟨y.val,closedBall_subset_closedBall (by exact_mod_cast hrs) y.property⟩
      refine ⟨f x,mem_range_self _,?_⟩
      change dist (t y.val) (l y.val) ≤ _
      rw [dist_comm, hPair]
      linarith
  let small := closedBall X.root (r : ℝ)
  let big := closedBall X.root (s : ℝ)
  let shell := big \ small
  have hsmallbig : small ⊆ big := closedBall_subset_closedBall (by exact_mod_cast hrs)
  have hpart : X.measure.restrict big = X.measure.restrict small + X.measure.restrict shell := by
    have hUnion : small ∪ shell = big := by
      change small ∪ (big \ small) = big
      ext x
      constructor
      · rintro (hx | hx)
        · exact hsmallbig hx
        · exact hx.1
      · intro hx
        by_cases hx' : x ∈ small
        · exact Or.inl hx'
        · exact Or.inr ⟨hx,hx'⟩
    rw [← hUnion,Measure.restrict_union (disjoint_sdiff_right) (isClosed_closedBall.measurableSet.diff
      isClosed_closedBall.measurableSet)]
  let _ : IsFiniteMeasure (X.measure.restrict big) :=
    isFiniteMeasure_restrict.mpr ((isCompact_closedBall X.root (s : ℝ)).measure_lt_top (μ := X.measure)).ne
  let _ : IsFiniteMeasure (X.measure.restrict small) :=
    isFiniteMeasure_restrict.mpr ((isCompact_closedBall X.root (r : ℝ)).measure_lt_top (μ := X.measure)).ne
  let _ : IsFiniteMeasure (X.measure.restrict shell) := isFiniteMeasure_restrict.mpr
    ((measure_mono sdiff_subset).trans_lt ((isCompact_closedBall X.root (s : ℝ)).measure_lt_top (μ := X.measure))).ne
  let μ := (X.measure.restrict big).map l
  let ν := (X.measure.restrict small).map l
  let κ := (X.measure.restrict small).map t
  let ρ := (X.measure.restrict shell).map l
  let _ : IsFiniteMeasure μ := Measure.isFiniteMeasure_map _ _
  let _ : IsFiniteMeasure ν := Measure.isFiniteMeasure_map _ _
  let _ : IsFiniteMeasure κ := Measure.isFiniteMeasure_map _ _
  let _ : IsFiniteMeasure ρ := Measure.isFiniteMeasure_map _ _
  have hF : A.measure.map f = μ := by
    have h := closedBallSpace_measure X.toPointedMeasured s
    change A.measure.map f₀ = X.measure.restrict big at h
    rw [← Measure.map_map hl.continuous.measurable hf₀.continuous.measurable, h]
  have hG : B.measure.map g = κ := by
    have h := closedBallSpace_measure X.toPointedMeasured r
    change B.measure.map g₀ = X.measure.restrict small at h
    rw [← Measure.map_map ht.continuous.measurable hg₀.continuous.measurable, h]
  have hμ : μ = ν + ρ := by
    change (X.measure.restrict big).map l = _
    rw [hpart, Measure.map_add _ _ hl.continuous.measurable]
  have hMass : ρ univ = X.measure shell := by
    change (X.measure.restrict shell).map l univ = _
    rw [Measure.map_apply hl.continuous.measurable MeasurableSet.univ,preimage_univ,Measure.restrict_apply_univ]
  have hLP₁ : levyProkhorovDist μ ν ≤ (X.measure shell).toReal := by
    rw [hμ, ← hMass]
    exact levyProkhorovDist_add_measure_le ν ρ
  have hLP₂ : levyProkhorovDist ν κ ≤ δ := levyProkhorovDist_le_of_same_measure_pairing
    (X.measure.restrict small) l t hl.continuous.measurable ht.continuous.measurable δ hδ.le fun x => (hPair x).le
  have hLP := (levyProkhorovDist_triangle μ ν κ).trans (add_le_add hLP₁ hLP₂)
  have hUpper : compactGHP A.toPointedMeasured B.toPointedMeasured ≤
      commonAmbientGHPCost A.toPointedMeasured B.toPointedMeasured m' :=
    csInf_le (CompactMeasuredComparison.ghp_cost_set_bddBelow A B) ⟨m',hm',rfl⟩
  refine hUpper.trans ?_
  rw [hCost]
  unfold ambientCompactGHPCost
  rw [hRoot,hF,hG]
  change δ + _ + _ ≤ η + (X.measure shell).toReal + ε
  dsimp only [δ] at *
  linarith

end WP.V5.MeasuredGeometry
