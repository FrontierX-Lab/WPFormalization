import Papers.WP.Proof.Geometry.CompactProperEndpoint.MetricTopology

/-! Convert the common metric, area and root errors of (Y.13) to weak
convergence of the original compact GHP readouts. This is conditional on
the actual Skorokhod/common-code source and its common ambient estimates. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped ENNReal NNReal Topology

namespace WP.V5.Brownian

open Set Filter MeasureTheory Metric WP.V5.MeasuredGeometry

/-- The three simultaneous errors considered in the proof of (Y.13)
give the common ambient cost error on the exact same sample. -/
theorem finite_sphere_common_cost_tendsto_of_components
    {Ωs : ℕ → Type*} [∀ n, MeasurableSpace (Ωs n)] (P : ∀ n, Measure (Ωs n))
    (X Y : ∀ n, Ωs n → PointedMeasured)
    (m : ∀ n w, MetricSpace (X n w ⊕ Y n w)) :
    let R (n : ℕ) (w : Ωs n) :=
      let _ : MetricSpace (X n w ⊕ Y n w) := m n w
      dist (Sum.inl (X n w).root : X n w ⊕ Y n w) (Sum.inr (Y n w).root)
    let H (n : ℕ) (w : Ωs n) :=
      let _ : MetricSpace (X n w ⊕ Y n w) := m n w
      hausdorffDist (range (Sum.inl : X n w → X n w ⊕ Y n w))
        (range (Sum.inr : Y n w → X n w ⊕ Y n w))
    let V (n : ℕ) (w : Ωs n) :=
      let _ : MetricSpace (X n w ⊕ Y n w) := m n w
      let _ : MeasurableSpace (X n w ⊕ Y n w) := borel _
      levyProkhorovDist ((X n w).measure.map (Sum.inl : X n w → X n w ⊕ Y n w))
        ((Y n w).measure.map (Sum.inr : Y n w → X n w ⊕ Y n w))
    (∀ ε > 0, Tendsto (fun n => P n {w | ε < R n w}) atTop (𝓝 0)) →
    (∀ ε > 0, Tendsto (fun n => P n {w | ε < H n w}) atTop (𝓝 0)) →
    (∀ ε > 0, Tendsto (fun n => P n {w | ε < V n w}) atTop (𝓝 0)) →
    ∀ ε > 0, Tendsto (fun n => P n {w | ε < commonAmbientGHPCost (X n w) (Y n w) (m n w)})
      atTop (𝓝 0) := by
  intro R H V hR hH hV ε hε
  let a := ε/3
  have ha : 0<a := by dsimp only [a]; positivity
  have hSum := ((hR a ha).add (hH a ha)).add (hV a ha)
  simp only [add_zero] at hSum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hSum (fun _ => bot_le) ?_
  intro n
  have hSub : {w | ε < commonAmbientGHPCost (X n w) (Y n w) (m n w)} ⊆
      ({w | a < R n w} ∪ {w | a < H n w}) ∪ {w | a < V n w} := by
    intro w hw
    by_contra hh
    have hAll := not_or.mp hh
    have hFirst := not_or.mp hAll.1
    have r : R n w ≤ a := le_of_not_gt (show ¬ a < R n w from hFirst.1)
    have h : H n w ≤ a := le_of_not_gt (show ¬ a < H n w from hFirst.2)
    have v : V n w ≤ a := le_of_not_gt (show ¬ a < V n w from hAll.2)
    change ε < R n w + H n w + V n w at hw
    dsimp only [a] at r h v
    linarith only [r,h,v,hw]
  exact (measure_mono hSub).trans ((measure_union_le _ _).trans
    (add_le_add_left (measure_union_le _ _) _))

/-- A coupled compact GHP error tending to zero in probability transports
the fixed original marginal to the limiting law. -/
theorem compact_ghp_law_of_coupled_dist
    {Ωs : ℕ → Type*} [∀ n, MeasurableSpace (Ωs n)]
    (P : ∀ n, Measure (Ωs n)) [∀ n, IsProbabilityMeasure (P n)]
    (A B : ∀ n, Ωs n → CompactGHP)
    (hX : ∀ n, Measurable (A n)) (hY : ∀ n, Measurable (B n))
    (ν : ProbabilityMeasure CompactGHP) (hLaw : ∀ n, (P n).map (B n) = ν.toMeasure) :
    let _ : MetricSpace CompactGHP := CompactProper.compactClassMetric
    (∀ ε > 0, Tendsto (fun n => P n {ω | ε < dist (A n ω) (B n ω)}) atTop (𝓝 0)) →
    let U (n : ℕ) : ProbabilityMeasure CompactGHP :=
      ⟨(P n).map (A n), (Measure.isProbabilityMeasure_map_iff (hX n).aemeasurable).mpr inferInstance⟩
    Tendsto U atTop (𝓝 ν) := by
  intro instMetric hDist μ
  let _ : MetricSpace CompactGHP := instMetric
  have hLP : Tendsto (fun n => levyProkhorovDist (μ n).toMeasure ν.toMeasure) atTop (𝓝 0) := by
    apply tendsto_order.mpr
    refine ⟨fun c hc => Eventually.of_forall fun n => hc.trans_le ENNReal.toReal_nonneg,?_⟩
    intro ε hε
    let δ := ε/2
    have hδ : 0<δ := half_pos hε
    have hD := hDist δ hδ
    filter_upwards [hD.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hδ))] with n hn
    refine lt_of_le_of_lt (b:=δ) ?_ (half_lt_self hε)
    apply levyProkhorovDist_le_of_forall_le _ _ hδ.le
    intro t S ht hS
    change (P n).map (A n) S ≤ ν.toMeasure (thickening t S)+ENNReal.ofReal t
    rw [← hLaw n,Measure.map_apply (hX n) hS,
      Measure.map_apply (hY n) isOpen_thickening.measurableSet]
    let D := {w : Ωs n | δ < dist (A n w) (B n w)}
    have hSub : (A n) ⁻¹' S ⊆ (B n) ⁻¹' thickening t S ∪ D := by
      intro w hw
      by_cases h : w ∈ D
      · exact Or.inr h
      · exact Or.inl (mem_thickening_iff.mpr ⟨A n w,hw,
          (dist_comm (B n w) (A n w)).trans_lt
            ((le_of_not_gt h).trans_lt ht)⟩)
    exact (measure_mono hSub).trans ((measure_union_le _ _).trans
      (add_le_add_right (hn.le.trans (ENNReal.ofReal_le_ofReal ht.le)) _))
  have hT : Tendsto (fun n => LevyProkhorov.ofMeasure (μ n)) atTop
      (𝓝 (LevyProkhorov.ofMeasure ν)) :=
    tendsto_iff_dist_tendsto_zero.mpr hLP
  exact (LevyProkhorov.continuous_toMeasure_probabilityMeasure.continuousAt.tendsto.comp hT)

/-- If the two original laws have compatible common metrics with joint
GHP cost tending to zero in probability, the compact measured law of the
actual source converges to the fixed other marginal. The metric, mass and
point may be compared in a sample-dependent common ambient metric. -/
theorem finite_sphere_compact_ghp_law_of_common_cost
    {Ωs : ℕ → Type*} [∀ n, MeasurableSpace (Ωs n)]
    (P : ∀ n, Measure (Ωs n)) [∀ n, IsProbabilityMeasure (P n)]
    (X Y : ∀ n, Ωs n → CompactPointedMeasured)
    (hX : ∀ n, Measurable (fun w => toCompactGHP (X n w)))
    (hY : ∀ n, Measurable (fun w => toCompactGHP (Y n w)))
    (ν : ProbabilityMeasure CompactGHP)
    (hLaw : ∀ n, (P n).map (fun w => toCompactGHP (Y n w)) = ν.toMeasure)
    (m : ∀ n ω, MetricSpace (X n ω ⊕ Y n ω))
    (hM : ∀ n ω, CompatibleSumMetric (X n ω).toPointedMeasured (Y n ω).toPointedMeasured (m n ω))
    (hCost : ∀ ε > 0, Tendsto (fun n => P n
      {ω | ε < commonAmbientGHPCost (X n ω).toPointedMeasured (Y n ω).toPointedMeasured (m n ω)})
        atTop (𝓝 0)) :
    let _ : MetricSpace CompactGHP := CompactProper.compactClassMetric
    let U (n : ℕ) : ProbabilityMeasure CompactGHP :=
      ⟨(P n).map (fun w => toCompactGHP (X n w)),
        (Measure.isProbabilityMeasure_map_iff (hX n).aemeasurable).mpr inferInstance⟩
    Tendsto U atTop (𝓝 ν) := by
  intro instMetric U
  let _ : MetricSpace CompactGHP := instMetric
  let A (n : ℕ) (w : Ωs n) := toCompactGHP (X n w)
  let B (n : ℕ) (w : Ωs n) := toCompactGHP (Y n w)
  have hGeom (n : ℕ) (w : Ωs n) : dist (A n w) (B n w) ≤
      commonAmbientGHPCost (X n w).toPointedMeasured (Y n w).toPointedMeasured (m n w) := by
    change compactGHPDistance (toCompactGHP (X n w)) (toCompactGHP (Y n w)) ≤ _
    have he : compactGHPDistance (toCompactGHP (X n w)) (toCompactGHP (Y n w)) =
      compactGHP (X n w).toPointedMeasured (Y n w).toPointedMeasured :=
      CompactGHPQuotient.representative_inf_eq (X n w) (Y n w)
    rw [he]
    apply csInf_le
    · refine ⟨0,?_⟩
      rintro _ ⟨q,_,rfl⟩
      unfold commonAmbientGHPCost
      exact add_nonneg (add_nonneg dist_nonneg hausdorffDist_nonneg) ENNReal.toReal_nonneg
    · exact ⟨m n w,hM n w,rfl⟩
  have hDist (ε : ℝ) (hε : 0 < ε) :
      Tendsto (fun n => P n {ω | ε < dist (A n ω) (B n ω)}) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hCost ε hε)
      (fun _ => bot_le) (fun n => measure_mono fun w h => h.trans_le (hGeom n w))
  exact compact_ghp_law_of_coupled_dist P A B hX hY ν hLaw hDist

end WP.V5.Brownian
