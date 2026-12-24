import Papers.WP.Proof.Geometry.CompactGHPMetric.Transport

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric MeasureTheory
open scoped ENNReal

namespace WP.V5.MeasuredGeometry

private theorem common_ambient_costs_triangle {V : Type*} [MetricSpace V] [MeasurableSpace V] [BorelSpace V]
    (X Y Z : CompactPointedMeasured) (f : X → V) (g h : Y → V) (k : Z → V)
    (hf : Isometry f) (hg : Isometry g) (hh : Isometry h)
    (ε : ℝ) (hε : 0 ≤ ε) (hPair : ∀ y, dist (g y) (h y) ≤ ε) :
    ambientCompactGHPCost X Z f k ≤
      ambientCompactGHPCost X Y f g + ambientCompactGHPCost Y Z h k + 3 * ε ∧
    ambientCompactGPCost X Z f k ≤
      ambientCompactGPCost X Y f g + ambientCompactGPCost Y Z h k + 3 * ε := by
  let _ : CompactSpace X := X.compact
  let _ : CompactSpace Y := Y.compact
  let _ : CompactSpace Z := Z.compact
  let _ : IsFiniteMeasure X.measure := X.finite
  let _ : IsFiniteMeasure Y.measure := Y.finite
  let _ : IsFiniteMeasure Z.measure := Z.finite
  let _ : IsFiniteMeasure (X.measure.map f) := Measure.isFiniteMeasure_map _ _
  let _ : IsFiniteMeasure (Y.measure.map g) := Measure.isFiniteMeasure_map _ _
  let _ : IsFiniteMeasure (Y.measure.map h) := Measure.isFiniteMeasure_map _ _
  let _ : IsFiniteMeasure (Z.measure.map k) := Measure.isFiniteMeasure_map _ _
  have hR := dist_triangle4 (f X.root) (g Y.root) (h Y.root) (k Z.root)
  have hMiddle := hPair Y.root
  have hH₀ : hausdorffDist (range g) (range h) ≤ ε := by
    apply hausdorffDist_le_of_mem_dist hε
    · rintro _ ⟨y,rfl⟩
      exact ⟨h y,mem_range_self y,hPair y⟩
    · rintro _ ⟨y,rfl⟩
      exact ⟨g y,mem_range_self y,by rw [dist_comm]; exact hPair y⟩
  have hFin (A B : CompactPointedMeasured) (u : A → V) (v : B → V)
      (hu : Isometry u) (hv : Isometry v) : hausdorffEDist (range u) (range v) ≠ ⊤ := by
    let _ : CompactSpace A := A.compact
    let _ : CompactSpace B := B.compact
    exact hausdorffEDist_ne_top_of_nonempty_of_bounded
      ⟨u A.root,mem_range_self A.root⟩ ⟨v B.root,mem_range_self B.root⟩
      (isCompact_range hu.continuous).isBounded (isCompact_range hv.continuous).isBounded
  have hH₁ := hausdorffDist_triangle (u := range k) (hFin X Y f g hf hg)
  have hH₂ := hausdorffDist_triangle (u := range k) (hFin Y Y g h hg hh)
  have hLP₀ := levyProkhorovDist_le_of_same_measure_pairing Y.measure g h
    hg.continuous.measurable hh.continuous.measurable ε hε hPair
  have hLP₁ := levyProkhorovDist_triangle (X.measure.map f) (Y.measure.map g) (Z.measure.map k)
  have hLP₂ := levyProkhorovDist_triangle (Y.measure.map g) (Y.measure.map h) (Z.measure.map k)
  constructor
  · unfold ambientCompactGHPCost
    linarith
  · unfold ambientCompactGPCost
    linarith

/-- Gluing along the common whole middle space preserves the two old
costs and introduces only three copies of the arbitrarily small gap. -/
private theorem compatible_sum_cost_gluing (X Y Z : CompactPointedMeasured)
    (m₁ : MetricSpace (X ⊕ Y)) (m₂ : MetricSpace (Y ⊕ Z))
    (h₁ : CompatibleSumMetric X.toPointedMeasured Y.toPointedMeasured m₁)
    (h₂ : CompatibleSumMetric Y.toPointedMeasured Z.toPointedMeasured m₂)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ m₃ : MetricSpace (X ⊕ Z), CompatibleSumMetric X.toPointedMeasured Z.toPointedMeasured m₃ ∧
      (commonAmbientGHPCost X.toPointedMeasured Z.toPointedMeasured m₃ ≤
        commonAmbientGHPCost X.toPointedMeasured Y.toPointedMeasured m₁ +
        commonAmbientGHPCost Y.toPointedMeasured Z.toPointedMeasured m₂ + 3 * ε) ∧
      commonAmbientGPCost X.toPointedMeasured Z.toPointedMeasured m₃ ≤
        commonAmbientGPCost X.toPointedMeasured Y.toPointedMeasured m₁ +
        commonAmbientGPCost Y.toPointedMeasured Z.toPointedMeasured m₂ + 3 * ε := by
  let _ : Nonempty Y := ⟨Y.root⟩
  let _ : MetricSpace (X ⊕ Y) := m₁
  let _ : MetricSpace (Y ⊕ Z) := m₂
  let i₁ : Y → X ⊕ Y := Sum.inr
  let i₂ : Y → Y ⊕ Z := Sum.inl
  have hI₁ : Isometry i₁ := h₁.2
  have hI₂ : Isometry i₂ := h₂.1
  let V := (X ⊕ Y) ⊕ (Y ⊕ Z)
  let m : MetricSpace V := Metric.glueMetricApprox i₁ i₂ ε hε (by
    intro p q
    simp only [hI₁.dist_eq,hI₂.dist_eq,sub_self,abs_zero]
    positivity)
  let _ : MetricSpace V := m
  let _ : TopologicalSpace V := m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  let _ : MeasurableSpace V := borel V
  let _ : BorelSpace V := ⟨rfl⟩
  let a : X ⊕ Y → V := Sum.inl
  let b : Y ⊕ Z → V := Sum.inr
  have ha : Isometry a := Isometry.of_dist_eq fun _ _ => rfl
  have hb : Isometry b := Isometry.of_dist_eq fun _ _ => rfl
  let f : X → V := a ∘ Sum.inl
  let g : Y → V := a ∘ i₁
  let h : Y → V := b ∘ i₂
  let k : Z → V := b ∘ Sum.inr
  let j : X ⊕ Z → V := Sum.map (Sum.inl : X → X ⊕ Y) (Sum.inr : Z → Y ⊕ Z)
  have hj : Function.Injective j := Sum.map_injective.mpr ⟨Sum.inl_injective,Sum.inr_injective⟩
  let m₃ : MetricSpace (X ⊕ Z) := MetricSpace.induced j hj m
  let _ : MetricSpace (X ⊕ Z) := m₃
  have hf : Isometry f := ha.comp h₁.1
  have hg : Isometry g := ha.comp hI₁
  have hh : Isometry h := hb.comp hI₂
  have hk : Isometry k := hb.comp h₂.2
  have hm₃ : CompatibleSumMetric X.toPointedMeasured Z.toPointedMeasured m₃ := by
    constructor <;> apply Isometry.of_dist_eq
    · exact hf.dist_eq
    · exact hk.dist_eq
  have hJ : Isometry j := Isometry.of_dist_eq fun _ _ => rfl
  have hC₁ := common_ambient_costs_eq_of_isometry X Y m₁ h₁ a ha
  have hC₂ := common_ambient_costs_eq_of_isometry Y Z m₂ h₂ b hb
  have hC₃ := common_ambient_costs_eq_of_isometry X Z m₃ hm₃ j hJ
  refine ⟨m₃,hm₃,?_,?_⟩
  · rw [hC₁.1,hC₂.1,hC₃.1]
    exact (common_ambient_costs_triangle X Y Z f g h k hf hg hh ε hε.le
      (fun y => (Metric.glueDist_glued_points i₁ i₂ ε y).le)).1
  · rw [hC₁.2,hC₂.2,hC₃.2]
    exact (common_ambient_costs_triangle X Y Z f g h k hf hg hh ε hε.le
      (fun y => (Metric.glueDist_glued_points i₁ i₂ ε y).le)).2

theorem compact_ghp_triangle (X Y Z : CompactPointedMeasured) :
    compactGHP X.toPointedMeasured Z.toPointedMeasured ≤
      compactGHP X.toPointedMeasured Y.toPointedMeasured + compactGHP Y.toPointedMeasured Z.toPointedMeasured := by
  apply le_of_forall_pos_le_add
  intro ε hε
  let r := ε / 5
  have hr : 0 < r := div_pos hε (by norm_num)
  obtain ⟨_,⟨m₁,h₁,rfl⟩,hb₁⟩ := (csInf_lt_iff (CompactMeasuredComparison.ghp_cost_set_bddBelow X Y)
    (CompactMeasuredComparison.ghp_cost_set_nonempty X Y)).mp (lt_add_of_pos_right _ hr)
  obtain ⟨_,⟨m₂,h₂,rfl⟩,hb₂⟩ := (csInf_lt_iff (CompactMeasuredComparison.ghp_cost_set_bddBelow Y Z)
    (CompactMeasuredComparison.ghp_cost_set_nonempty Y Z)).mp (lt_add_of_pos_right _ hr)
  obtain ⟨m₃,h₃,hBound,_⟩ := compatible_sum_cost_gluing X Y Z m₁ m₂ h₁ h₂ r hr
  have h := csInf_le (CompactMeasuredComparison.ghp_cost_set_bddBelow X Z)
    (show commonAmbientGHPCost X.toPointedMeasured Z.toPointedMeasured m₃ ∈ _ from ⟨m₃,h₃,rfl⟩)
  apply h.trans
  change commonAmbientGHPCost X.toPointedMeasured Y.toPointedMeasured m₁ <
    compactGHP X.toPointedMeasured Y.toPointedMeasured + r at hb₁
  change commonAmbientGHPCost Y.toPointedMeasured Z.toPointedMeasured m₂ <
    compactGHP Y.toPointedMeasured Z.toPointedMeasured + r at hb₂
  dsimp only [r] at hBound hb₁ hb₂
  linarith

theorem compact_gp_triangle (X Y Z : CompactPointedMeasured) :
    compactGP X.toPointedMeasured Z.toPointedMeasured ≤
      compactGP X.toPointedMeasured Y.toPointedMeasured + compactGP Y.toPointedMeasured Z.toPointedMeasured := by
  apply le_of_forall_pos_le_add
  intro ε hε
  let r := ε / 5
  have hr : 0 < r := div_pos hε (by norm_num)
  obtain ⟨_,⟨m₁,h₁,rfl⟩,hb₁⟩ := (csInf_lt_iff (CompactMeasuredComparison.gp_cost_set_bddBelow X Y)
    (CompactMeasuredComparison.gp_cost_set_nonempty X Y)).mp (lt_add_of_pos_right _ hr)
  obtain ⟨_,⟨m₂,h₂,rfl⟩,hb₂⟩ := (csInf_lt_iff (CompactMeasuredComparison.gp_cost_set_bddBelow Y Z)
    (CompactMeasuredComparison.gp_cost_set_nonempty Y Z)).mp (lt_add_of_pos_right _ hr)
  obtain ⟨m₃,h₃,_,hBound⟩ := compatible_sum_cost_gluing X Y Z m₁ m₂ h₁ h₂ r hr
  have h := csInf_le (CompactMeasuredComparison.gp_cost_set_bddBelow X Z)
    (show commonAmbientGPCost X.toPointedMeasured Z.toPointedMeasured m₃ ∈ _ from ⟨m₃,h₃,rfl⟩)
  apply h.trans
  change commonAmbientGPCost X.toPointedMeasured Y.toPointedMeasured m₁ <
    compactGP X.toPointedMeasured Y.toPointedMeasured + r at hb₁
  change commonAmbientGPCost Y.toPointedMeasured Z.toPointedMeasured m₂ <
    compactGP Y.toPointedMeasured Z.toPointedMeasured + r at hb₂
  dsimp only [r] at hBound hb₁ hb₂
  linarith

end WP.V5.MeasuredGeometry
