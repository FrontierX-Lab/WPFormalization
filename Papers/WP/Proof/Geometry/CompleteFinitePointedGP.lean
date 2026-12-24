import Papers.WP.Proof.Geometry.CompactGHPMetric.Transport
import Papers.WP.Proof.Geometry.RootedGPProjectionTransport

/-! Global pointed GP comparison for complete carriers of finite mass.
Completeness replaces compactness in the sum topology and isometry
arguments. The metric and measure remain the original ambient ones. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Metric MeasureTheory
open scoped ENNReal

namespace WP.V5.MeasuredGeometry

private theorem compatible_complete_sum_complete (X Y : PointedMeasured)
    [CompleteSpace X] [CompleteSpace Y] (m : MetricSpace (X ⊕ Y)) (hm : CompatibleSumMetric X Y m) :
    @CompleteSpace (X ⊕ Y) m.toPseudoMetricSpace.toUniformSpace := by
  let _ : MetricSpace (X ⊕ Y) := m
  let _ : UniformSpace (X ⊕ Y) := m.toPseudoMetricSpace.toUniformSpace
  have hL : Isometry (Sum.inl : X → X ⊕ Y) := hm.1
  have hR : Isometry (Sum.inr : Y → X ⊕ Y) := hm.2
  apply completeSpace_of_isComplete_univ
  have hCover : range (Sum.inl : X → X ⊕ Y) ∪ range (Sum.inr : Y → X ⊕ Y) = univ := by
    ext x
    cases x <;> simp
  rw [← hCover]
  exact (hL.isUniformInducing.isComplete_range).union hR.isUniformInducing.isComplete_range

private theorem compatible_complete_sum_topology (X Y : PointedMeasured)
    [CompleteSpace X] [CompleteSpace Y] (m : MetricSpace (X ⊕ Y)) (hm : CompatibleSumMetric X Y m) :
    m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace =
      (instTopologicalSpaceSum : TopologicalSpace (X ⊕ Y)) := by
  let _ : MetricSpace (X ⊕ Y) := m
  let T := m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  let _ : TopologicalSpace (X ⊕ Y) := T
  have hL : Isometry (Sum.inl : X → X ⊕ Y) := hm.1
  have hR : Isometry (Sum.inr : Y → X ⊕ Y) := hm.2
  apply TopologicalSpace.ext_iff.mpr
  intro S
  constructor
  · intro hS
    exact isOpen_sum_iff.mpr ⟨hS.preimage hL.continuous,hS.preimage hR.continuous⟩
  · intro hS
    obtain ⟨hLeft,hRight⟩ := isOpen_sum_iff.mp hS
    have hCover : Sᶜ = (Sum.inl : X → X ⊕ Y) '' ((Sum.inl : X → X ⊕ Y) ⁻¹' Sᶜ) ∪
        (Sum.inr : Y → X ⊕ Y) '' ((Sum.inr : Y → X ⊕ Y) ⁻¹' Sᶜ) := by
      ext x
      cases x <;> simp
    apply isClosed_compl_iff.mp
    rw [hCover]
    exact (hL.isClosedEmbedding.isClosedMap _ hLeft.isClosed_compl).union
      (hR.isClosedEmbedding.isClosedMap _ hRight.isClosed_compl)

private def completeAmbientGPCost {V : Type*} [MetricSpace V] [MeasurableSpace V]
    (X Y : PointedMeasured) (f : X → V) (g : Y → V) : ℝ :=
  dist (f X.root) (g Y.root) + levyProkhorovDist (X.measure.map f) (Y.measure.map g)

private theorem complete_common_gp_cost_eq_of_isometry {V : Type*} [MetricSpace V]
    [MeasurableSpace V] [BorelSpace V]
    (X Y : PointedMeasured) [CompleteSpace X] [CompleteSpace Y] (m : MetricSpace (X ⊕ Y))
    (hm : CompatibleSumMetric X Y m) (f : X ⊕ Y → V)
    (hf : let _ : MetricSpace (X ⊕ Y) := m; Isometry f) :
    commonAmbientGPCost X Y m = completeAmbientGPCost X Y (f ∘ Sum.inl) (f ∘ Sum.inr) := by
  let _ : MetricSpace (X ⊕ Y) := m
  let _ : UniformSpace (X ⊕ Y) := m.toPseudoMetricSpace.toUniformSpace
  let _ : TopologicalSpace (X ⊕ Y) := m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  let _ : CompleteSpace (X ⊕ Y) := compatible_complete_sum_complete X Y m hm
  let _ : MeasurableSpace (X ⊕ Y) := @borel (X ⊕ Y) instTopologicalSpaceSum
  let _ : BorelSpace (X ⊕ Y) :=
    ⟨congrArg (fun t => @borel (X ⊕ Y) t) (compatible_complete_sum_topology X Y m hm).symm⟩
  have hIso : Isometry f := hf
  have hE : MeasurableEmbedding f := hIso.isClosedEmbedding.measurableEmbedding
  let l : X → X ⊕ Y := Sum.inl
  let r : Y → X ⊕ Y := Sum.inr
  have hL : Isometry l := hm.1
  have hR : Isometry r := hm.2
  have hMass : levyProkhorovDist (X.measure.map (f ∘ l)) (Y.measure.map (f ∘ r)) =
      levyProkhorovDist (X.measure.map l) (Y.measure.map r) := by
    rw [← Measure.map_map hE.measurable hL.continuous.measurable,
      ← Measure.map_map hE.measurable hR.continuous.measurable,
      levyProkhorovDist_map_isometry_eq f hIso hE]
  change completeAmbientGPCost X Y l r = completeAmbientGPCost X Y (f ∘ l) (f ∘ r)
  unfold completeAmbientGPCost
  simp only [Function.comp_apply,hIso.dist_eq,hMass]

private theorem complete_gp_sum_gluing (X Y Z : PointedMeasured)
    [CompleteSpace X] [CompleteSpace Y] [CompleteSpace Z]
    [IsFiniteMeasure X.measure] [IsFiniteMeasure Y.measure] [IsFiniteMeasure Z.measure]
    (m₁ : MetricSpace (X ⊕ Y)) (m₂ : MetricSpace (Y ⊕ Z))
    (h₁ : CompatibleSumMetric X Y m₁) (h₂ : CompatibleSumMetric Y Z m₂)
    (r : ℝ) (hr : 0 < r) :
    ∃ m₃ : MetricSpace (X ⊕ Z), CompatibleSumMetric X Z m₃ ∧
      commonAmbientGPCost X Z m₃ ≤ commonAmbientGPCost X Y m₁ + commonAmbientGPCost Y Z m₂ + 3 * r := by
  let _ : Nonempty Y := ⟨Y.root⟩
  let _ : MetricSpace (X ⊕ Y) := m₁
  let _ : MetricSpace (Y ⊕ Z) := m₂
  let i₁ : Y → X ⊕ Y := Sum.inr
  let i₂ : Y → Y ⊕ Z := Sum.inl
  have hI₁ : Isometry i₁ := h₁.2
  have hI₂ : Isometry i₂ := h₂.1
  let V := (X ⊕ Y) ⊕ (Y ⊕ Z)
  let m : MetricSpace V := Metric.glueMetricApprox i₁ i₂ r hr (by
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
  have hm₃ : CompatibleSumMetric X Z m₃ := by
    constructor <;> apply Isometry.of_dist_eq
    · exact hf.dist_eq
    · exact hk.dist_eq
  have hJ : Isometry j := Isometry.of_dist_eq fun _ _ => rfl
  have hC₁ := complete_common_gp_cost_eq_of_isometry X Y m₁ h₁ a ha
  have hC₂ := complete_common_gp_cost_eq_of_isometry Y Z m₂ h₂ b hb
  have hC₃ := complete_common_gp_cost_eq_of_isometry X Z m₃ hm₃ j hJ
  refine ⟨m₃,hm₃,?_⟩
  rw [hC₁,hC₂,hC₃]
  change completeAmbientGPCost X Z f k ≤ completeAmbientGPCost X Y f g + completeAmbientGPCost Y Z h k + 3 * r
  let _ : IsFiniteMeasure (X.measure.map f) := Measure.isFiniteMeasure_map _ _
  let _ : IsFiniteMeasure (Y.measure.map g) := Measure.isFiniteMeasure_map _ _
  let _ : IsFiniteMeasure (Y.measure.map h) := Measure.isFiniteMeasure_map _ _
  let _ : IsFiniteMeasure (Z.measure.map k) := Measure.isFiniteMeasure_map _ _
  have hPair (y : Y) : dist (g y) (h y) = r := Metric.glueDist_glued_points i₁ i₂ r y
  have hRoot := dist_triangle4 (f X.root) (g Y.root) (h Y.root) (k Z.root)
  have hLP₀ := levyProkhorovDist_le_of_same_measure_pairing Y.measure g h
    hg.continuous.measurable hh.continuous.measurable r hr.le (fun y => (hPair y).le)
  have hLP₁ := levyProkhorovDist_triangle (X.measure.map f) (Y.measure.map g) (Z.measure.map k)
  have hLP₂ := levyProkhorovDist_triangle (Y.measure.map g) (Y.measure.map h) (Z.measure.map k)
  unfold completeAmbientGPCost
  linarith only [hPair Y.root,hRoot,hLP₀,hLP₁,hLP₂,hr.le]

/-- The original global pointed GP cost has the triangle inequality for
complete finite-mass carriers, including the original untrimmed WP sphere. -/
theorem complete_finite_pointed_gp_triangle (X Y Z : PointedMeasured)
    [CompleteSpace X] [CompleteSpace Y] [CompleteSpace Z]
    [IsFiniteMeasure X.measure] [IsFiniteMeasure Y.measure] [IsFiniteMeasure Z.measure] :
    compactGP X Z ≤ compactGP X Y + compactGP Y Z := by
  let C (A B : PointedMeasured) := {δ : ℝ | ∃ m : MetricSpace (A ⊕ B),
    CompatibleSumMetric A B m ∧ δ = commonAmbientGPCost A B m}
  have hNonempty (A B : PointedMeasured) : (C A B).Nonempty :=
    ⟨_,Metric.metricSpaceSum,⟨Metric.isometry_inl,Metric.isometry_inr⟩,rfl⟩
  have hBound (A B : PointedMeasured) : BddBelow (C A B) := by
    refine ⟨0,?_⟩
    rintro _ ⟨m,_,rfl⟩
    unfold commonAmbientGPCost
    exact add_nonneg dist_nonneg ENNReal.toReal_nonneg
  apply le_of_forall_pos_le_add
  intro ε hε
  let r := ε / 5
  have hr := div_pos hε (by norm_num : (0 : ℝ) < 5)
  obtain ⟨_,⟨m₁,h₁,rfl⟩,hb₁⟩ := (csInf_lt_iff (hBound X Y) (hNonempty X Y)).mp
    (lt_add_of_pos_right (sInf (C X Y)) hr)
  obtain ⟨_,⟨m₂,h₂,rfl⟩,hb₂⟩ := (csInf_lt_iff (hBound Y Z) (hNonempty Y Z)).mp
    (lt_add_of_pos_right (sInf (C Y Z)) hr)
  obtain ⟨m₃,h₃,hCost⟩ := complete_gp_sum_gluing X Y Z m₁ m₂ h₁ h₂ r hr
  have h := csInf_le (hBound X Z) (show commonAmbientGPCost X Z m₃ ∈ C X Z from ⟨m₃,h₃,rfl⟩)
  change compactGP X Z ≤ _ at h
  change commonAmbientGPCost X Y m₁ < compactGP X Y + r at hb₁
  change commonAmbientGPCost Y Z m₂ < compactGP Y Z + r at hb₂
  dsimp only [r] at hCost hb₁ hb₂
  linarith only [h,hCost,hb₁,hb₂]

theorem complete_finite_pointed_gp_self (X : PointedMeasured) : compactGP X X = 0 := by
  apply le_antisymm _ (compact_gp_nonneg X X)
  apply rooted_gp_le_of_finite_projection X X id isometry_id rfl id measurable_id Measure.map_id 0 le_rfl
  simp

private theorem complete_gp_le_swap (X Y : PointedMeasured) [CompleteSpace X] [CompleteSpace Y] :
    compactGP X Y ≤ compactGP Y X := by
  let C (A B : PointedMeasured) := {δ : ℝ | ∃ m : MetricSpace (A ⊕ B),
    CompatibleSumMetric A B m ∧ δ = commonAmbientGPCost A B m}
  have hNonempty (A B : PointedMeasured) : (C A B).Nonempty :=
    ⟨_,Metric.metricSpaceSum,⟨Metric.isometry_inl,Metric.isometry_inr⟩,rfl⟩
  have hBound (A B : PointedMeasured) : BddBelow (C A B) := by
    refine ⟨0,?_⟩
    rintro _ ⟨m,_,rfl⟩
    unfold commonAmbientGPCost
    exact add_nonneg dist_nonneg ENNReal.toReal_nonneg
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨_,⟨m,hm,rfl⟩,hb⟩ := (csInf_lt_iff (hBound Y X) (hNonempty Y X)).mp
    (lt_add_of_pos_right (sInf (C Y X)) hε)
  let _ : MetricSpace (Y ⊕ X) := m
  let _ : TopologicalSpace (Y ⊕ X) := m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  let _ : MeasurableSpace (Y ⊕ X) := @borel (Y ⊕ X) instTopologicalSpaceSum
  let _ : BorelSpace (Y ⊕ X) :=
    ⟨congrArg (fun t => @borel (Y ⊕ X) t) (compatible_complete_sum_topology Y X m hm).symm⟩
  let e : X ⊕ Y ≃ Y ⊕ X := Equiv.sumComm X Y
  let m' : MetricSpace (X ⊕ Y) := MetricSpace.induced e e.injective m
  let _ : MetricSpace (X ⊕ Y) := m'
  have hE : Isometry e := Isometry.of_dist_eq fun _ _ => rfl
  have hm' : CompatibleSumMetric X Y m' := by
    constructor <;> apply Isometry.of_dist_eq
    · exact hm.2.dist_eq
    · exact hm.1.dist_eq
  have he : commonAmbientGPCost X Y m' = commonAmbientGPCost Y X m := by
    change _ = completeAmbientGPCost Y X Sum.inl Sum.inr
    rw [complete_common_gp_cost_eq_of_isometry X Y m' hm' e hE]
    change completeAmbientGPCost X Y Sum.inr Sum.inl = _
    unfold completeAmbientGPCost
    rw [dist_comm,levyProkhorovDist_comm]
  have h := csInf_le (hBound X Y) (show commonAmbientGPCost X Y m' ∈ C X Y from ⟨m',hm',rfl⟩)
  rw [he] at h
  exact h.trans hb.le

theorem complete_finite_pointed_gp_symm (X Y : PointedMeasured) [CompleteSpace X] [CompleteSpace Y] :
    compactGP X Y = compactGP Y X := le_antisymm (complete_gp_le_swap X Y) (complete_gp_le_swap Y X)

private theorem finite_levyProkhorov_le_total_deficit {A : Type*} [MetricSpace A] [MeasurableSpace A]
    [OpensMeasurableSpace A] (μ ν : Measure A) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hν : ν ≤ μ) :
    levyProkhorovDist μ ν ≤ ((μ univ) - (ν univ)).toReal := by
  let e := μ univ - ν univ
  have hE : e ≠ ⊤ := ne_top_of_le_ne_top (measure_ne_top μ _) tsub_le_self
  have hD (S : Set A) (hS : MeasurableSet S) : μ S ≤ ν S + e := by
    apply (ENNReal.toReal_le_toReal (measure_ne_top μ _) (ENNReal.add_ne_top.mpr ⟨measure_ne_top ν _,hE⟩)).mp
    have hM := congrArg ENNReal.toReal (measure_add_measure_compl (μ := μ) hS)
    have hN := congrArg ENNReal.toReal (measure_add_measure_compl (μ := ν) hS)
    rw [ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _)] at hM
    rw [ENNReal.toReal_add (measure_ne_top ν _) (measure_ne_top ν _)] at hN
    have hC := ENNReal.toReal_mono (measure_ne_top μ Sᶜ) (hν Sᶜ)
    rw [ENNReal.toReal_add (measure_ne_top ν _) hE,
      ENNReal.toReal_sub_of_le (hν univ) (measure_ne_top μ _)]
    linarith only [hM,hN,hC]
  change levyProkhorovDist μ ν ≤ e.toReal
  apply ENNReal.toReal_le_of_le_ofReal ENNReal.toReal_nonneg
  rw [ENNReal.ofReal_toReal hE]
  apply levyProkhorovEDist_le_of_forall
  intro r S hr hrt hS
  have hz : 0 < r.toReal := ENNReal.toReal_pos (ne_of_gt (bot_le.trans_lt hr)) hrt.ne
  have hSub : S ⊆ thickening r.toReal S := fun x hx => mem_thickening_iff.mpr ⟨x,hx,by simpa using hz⟩
  exact ⟨(hD S hS).trans (add_le_add (measure_mono hSub) hr.le),
    (hν S).trans ((measure_mono hSub).trans (le_add_of_nonneg_right bot_le))⟩

/-- A compact included carrier may keep any dominated part of the area.
The global original GP cost is bounded by the omitted area mass. -/
theorem complete_finite_gp_le_of_dominated_inclusion (X Y : PointedMeasured)
    [CompleteSpace X] [CompleteSpace Y] [IsFiniteMeasure X.measure] [IsFiniteMeasure Y.measure]
    (f : Y → X) (hf : Isometry f) (hRoot : f Y.root = X.root) (hDom : Y.measure.map f ≤ X.measure) :
    compactGP X Y ≤ (X.measure univ - Y.measure univ).toReal := by
  apply le_of_forall_pos_le_add
  intro ε hε
  let r := ε / 2
  have hr : 0 < r := half_pos hε
  let _ : Nonempty Y := ⟨Y.root⟩
  let m := glueMetricApprox f (id : Y → Y) r hr (fun x y => by simp [hf.dist_eq,hr.le])
  let _ : MetricSpace (X ⊕ Y) := m
  let _ : TopologicalSpace (X ⊕ Y) := m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  let l : X → X ⊕ Y := Sum.inl
  let t : Y → X ⊕ Y := Sum.inr
  have hL : Isometry l := Isometry.of_dist_eq fun x y => glueDist.eq_1 f id r x y
  have hR : Isometry t := Isometry.of_dist_eq fun x y => glueDist.eq_2 f id r x y
  have hm : CompatibleSumMetric X Y m := ⟨hL,hR⟩
  let _ : MeasurableSpace (X ⊕ Y) := @borel (X ⊕ Y) instTopologicalSpaceSum
  let _ : BorelSpace (X ⊕ Y) :=
    ⟨congrArg (fun u => @borel (X ⊕ Y) u) (compatible_complete_sum_topology X Y m hm).symm⟩
  let μ := X.measure.map l
  let η := Y.measure.map (l ∘ f)
  let ν := Y.measure.map t
  let _ : IsFiniteMeasure μ := Measure.isFiniteMeasure_map _ _
  let _ : IsFiniteMeasure η := Measure.isFiniteMeasure_map _ _
  let _ : IsFiniteMeasure ν := Measure.isFiniteMeasure_map _ _
  have hM : η ≤ μ := by
    change Measure.map (l ∘ f) Y.measure ≤ _
    rw [← Measure.map_map hL.continuous.measurable hf.continuous.measurable]
    exact Measure.map_mono hDom hL.continuous.measurable
  have hU : μ univ = X.measure univ := Measure.map_apply hL.continuous.measurable MeasurableSet.univ
  have hV : η univ = Y.measure univ :=
    Measure.map_apply (hL.continuous.measurable.comp hf.continuous.measurable) MeasurableSet.univ
  have hDiff := finite_levyProkhorov_le_total_deficit μ η hM
  rw [hU,hV] at hDiff
  have hCross (y : Y) : dist (l (f y)) (t y) = r := glueDist_glued_points f id r y
  have hPair := levyProkhorovDist_le_of_same_measure_pairing Y.measure (l ∘ f) t
    (hL.continuous.measurable.comp hf.continuous.measurable) hR.continuous.measurable
    r hr.le (fun y => (hCross y).le)
  have hTri := levyProkhorovDist_triangle μ η ν
  have hGP : compactGP X Y ≤ commonAmbientGPCost X Y m := by
    apply csInf_le
    · refine ⟨0,?_⟩
      rintro _ ⟨m',_,rfl⟩
      unfold commonAmbientGPCost
      exact add_nonneg dist_nonneg ENNReal.toReal_nonneg
    · exact ⟨m,hm,rfl⟩
  change compactGP X Y ≤ dist (l X.root) (t Y.root) + levyProkhorovDist μ ν at hGP
  rw [← hRoot,hCross] at hGP
  change levyProkhorovDist η ν ≤ r at hPair
  dsimp only [r] at hGP hPair
  linarith only [hGP,hDiff,hPair,hTri]

end WP.V5.MeasuredGeometry
