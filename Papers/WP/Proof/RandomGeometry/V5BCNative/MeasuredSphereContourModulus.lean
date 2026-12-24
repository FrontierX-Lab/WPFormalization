import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.ContourSamples

/-! The contour modulus used in (Y.13) is controlled uniformly in
probability by the continuous labels of the actual limiting sphere code.
The controlling events are open in the path topology. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0

namespace WP.V5.Brownian.MeasuredReroot

open Set Filter Metric MeasureTheory WP.V5.Brownian.TangentCoding
open scoped unitInterval ENNReal _root_.Topology

def labelOscillationEvent (a δ : ℝ) : Set LifetimeLabelPaths :=
  {w | ∃ u v : I, |(u:ℝ)-(v:ℝ)| < δ ∧ a < |w.2 u - w.2 v|}

theorem isOpen_labelOscillationEvent (a δ : ℝ) : IsOpen (labelOscillationEvent a δ) := by
  let T := {uv : I × I // |(uv.1:ℝ)-(uv.2:ℝ)| < δ}
  have he : labelOscillationEvent a δ =
      ⋃ i : T, {w : LifetimeLabelPaths | a < |w.2 i.val.1 - w.2 i.val.2|} := by
    ext w
    constructor
    · rintro ⟨u,v,h,hL⟩
      exact mem_iUnion.mpr ⟨⟨(u,v),h⟩,hL⟩
    · intro h
      obtain ⟨i,hi⟩ := mem_iUnion.mp h
      exact ⟨i.val.1,i.val.2,i.property,hi⟩
  rw [he]
  apply isOpen_iUnion
  intro i
  exact isOpen_lt continuous_const
    ((((continuous_eval_const (i.val.1:ℝ)).comp continuous_snd).sub
      ((continuous_eval_const (i.val.2:ℝ)).comp continuous_snd)).abs)

private theorem abs_from_between {u v s : ℝ} (h : s ∈ uIcc u v) : |s-v| ≤ |u-v| := by
  rw [abs_le]
  by_cases huv : u ≤ v
  · rw [uIcc_of_le huv] at h
    rw [abs_of_nonpos (sub_nonpos.mpr huv)]
    constructor <;> linarith only [h.1,h.2,huv]
  · have hvu := le_of_not_ge huv
    rw [uIcc_of_ge hvu] at h
    rw [abs_of_nonneg (sub_nonneg.mpr hvu)]
    constructor <;> linarith only [h.1,h.2,hvu]

/-- Corresponding nearby times of the actual Brownian-sphere metric are
controlled by the modulus of the labels on the same closed excursion. -/
theorem sphere_contour_dist_le_of_small_label_oscillation
    (w : LifetimeLabelPaths) (a δ : ℝ) (h : w ∉ labelOscillationEvent a δ)
    (u v : I) (huv : |(u:ℝ)-(v:ℝ)| < δ) :
    dist (unitContourProjection w u) (unitContourProjection w v) ≤ 3*a := by
  have hAbs (s t : I) (hst : |(s:ℝ)-(t:ℝ)| < δ) : |w.2 s-w.2 t| ≤ a :=
    le_of_not_gt (fun hl => h ⟨s,t,hst,hl⟩)
  have hl : w.2 v-a ≤ sInf (w.2 '' uIcc (u:ℝ) v) := by
    refine le_csInf ((show (uIcc (u:ℝ) v).Nonempty from ⟨u,left_mem_uIcc⟩).image _) ?_
    rintro _ ⟨s,hs,rfl⟩
    have hs' : s ∈ I := ⟨(le_min u.property.1 v.property.1).trans hs.1,
      hs.2.trans (max_le u.property.2 v.property.2)⟩
    have hS := (abs_le.mp (hAbs ⟨s,hs'⟩ v ((abs_from_between hs).trans_lt huv))).1
    change -a ≤ w.2 s - w.2 v at hS
    linarith only [hS]
  have hWord := codeProjection_dist_le (finiteTreeSame 1 w.1) (finiteCost 1 w.2)
    (fun _ _ => ENNReal.ofReal_ne_top) u v
  change dist (unitContourProjection w u) (unitContourProjection w v) ≤
    (ENNReal.ofReal (circleLabelCost 1 w.2 u v)).toReal at hWord
  rw [ENNReal.toReal_ofReal (circleLabelCost_nonneg 1 w.2 w.2.continuous u v)] at hWord
  apply (hWord.trans (circleLabelCost_le_interval 1 w.2 u v)).trans
  have hUV := (abs_le.mp (hAbs u v huv)).2
  change w.2 u+w.2 v-2*sInf (w.2 '' uIcc (u:ℝ) v) ≤ 3*a
  linarith only [hl,hUV]

/-- For any finite limit contour law, the open events that detect
a prescribed label oscillation become arbitrarily small at small scales. -/
theorem small_label_oscillation_event
    (μ : Measure LifetimeLabelPaths) [IsFiniteMeasure μ] (a : ℝ) (ha : 0<a)
    (b : ℝ≥0∞) (hb : 0<b) : ∃ δ > 0, μ (labelOscillationEvent a δ) ≤ b := by
  let D (n : ℕ) := 1/((n+1:ℕ):ℝ)
  have hD : Tendsto D atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
  let B := fun n : ℕ => labelOscillationEvent a (D n)
  have hB : Antitone B := by
    intro i j hij w
    rintro ⟨u,v,hDist,hOsc⟩
    refine ⟨u,v,hDist.trans_le ?_,hOsc⟩
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1)
  have hInter : (⋂ n, B n) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro w hw
    have hc : Continuous (fun t : I => w.2 t) := w.2.continuous.comp continuous_subtype_val
    obtain ⟨δ,hδ,hSmall⟩ := Metric.uniformContinuous_iff.mp
      (isCompact_univ.uniformContinuousOn_of_continuous hc.continuousOn |>
        uniformContinuousOn_univ.mp) a ha
    obtain ⟨n,hn⟩ := ((tendsto_order.mp hD).2 δ hδ).exists
    obtain ⟨u,v,hU,hV⟩ := mem_iInter.mp hw n
    have h := hSmall (a:=u) (b:=v) (hU.trans hn)
    rw [Real.dist_eq] at h
    exact (not_lt_of_ge h.le) hV
  have hLimit := tendsto_measure_iInter_atTop
    (μ:=μ) (fun n => (isOpen_labelOscillationEvent a (D n)).measurableSet.nullMeasurableSet)
    hB ⟨0,measure_ne_top _ _⟩
  rw [hInter,measure_empty] at hLimit
  obtain ⟨n,hn⟩ := ((tendsto_order.mp hLimit).2 b hb).exists
  exact ⟨D n,by positivity,hn.le⟩

/-- Supply the original (Y.13) contour modulus premise on every embedding
of the same canonical limiting measured sphere law. The distance in the
ambient metric has exactly the stated original Brownian normalization. -/
theorem finite_sphere_ambient_contour_modulus
    {Ωs Es : ℕ → Type*} [∀ n, MeasurableSpace (Ωs n)] [∀ n, MetricSpace (Es n)]
    (P : ∀ n, Measure (Ωs n)) (μ : Measure LifetimeLabelPaths) [IsFiniteMeasure μ]
    (code : ∀ n, Ωs n → LifetimeLabelPaths) (hCode : ∀ n, Measurable (code n))
    (hLaw : ∀ n, (P n).map (code n) = μ) (p : ∀ n, Ωs n × I → Es n)
    (c : ℝ) (hc : 0<c)
    (hDist : ∀ n ω u v, dist (p n (ω,u)) (p n (ω,v)) =
      c*dist (unitContourProjection (code n ω) u) (unitContourProjection (code n ω) v)) :
    ∀ ε > 0, ∀ a : ℝ≥0∞, 0<a → ∃ δ > 0, ∀ᶠ n in atTop,
      P n {ω | ∃ u v : I, |(u:ℝ)-(v:ℝ)| < δ ∧ ε < dist (p n (ω,u)) (p n (ω,v))} ≤ a := by
  intro ε hε a ha
  let b := ε/(3*c)
  have hb : 0<b := div_pos hε (by positivity)
  obtain ⟨δ,hδ,hBound⟩ := small_label_oscillation_event μ b hb a ha
  refine ⟨δ,hδ,Eventually.of_forall fun n => ?_⟩
  have hInc : {ω | ∃ u v : I, |(u:ℝ)-(v:ℝ)| < δ ∧ ε < dist (p n (ω,u)) (p n (ω,v))} ⊆
      (code n) ⁻¹' labelOscillationEvent b δ := by
    rintro ω ⟨u,v,huv,hBad⟩
    by_contra hn
    have hB := sphere_contour_dist_le_of_small_label_oscillation (code n ω) b δ hn u v huv
    have h := mul_le_mul_of_nonneg_left hB hc.le
    rw [←hDist n ω u v] at h
    have he : c*(3*b)=ε := by dsimp only [b]; field_simp [hc.ne']
    exact (not_lt_of_ge (h.trans_eq he)) hBad
  apply (measure_mono hInc).trans
  rw [←Measure.map_apply (hCode n) (isOpen_labelOscillationEvent b δ).measurableSet,hLaw n]
  exact hBound

end WP.V5.Brownian.MeasuredReroot
