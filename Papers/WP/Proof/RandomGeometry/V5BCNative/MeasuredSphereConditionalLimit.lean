import Papers.WP.Proof.RandomGeometry.V5BCNative.MeasuredSphereConditionalArea

/-! The random conditional area comparison in (Y.13), in the same metric
embeddings that carry the contour and the two original root samples. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.Brownian

open Set Filter Metric MeasureTheory ProbabilityTheory
open WP.V5.Brownian.Classical.ConditionalTransport
open scoped unitInterval ENNReal Topology ProbabilityTheory

private theorem compProd_base_event_le {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    (P : Measure Ω) [SFinite P] (R : Kernel Ω Y) [IsMarkovKernel R] (s : Set Ω) :
    (P ⊗ₘ R) {w | w.1 ∈ s} ≤ P s := by
  apply (measure_mono (show {w : Ω × Y | w.1 ∈ s} ⊆ toMeasurable P s ×ˢ univ
    from fun w hw => ⟨subset_toMeasurable P s hw,mem_univ _⟩)).trans
  rw [Measure.compProd_apply_prod (measurableSet_toMeasurable P s) MeasurableSet.univ]
  simp only [measure_univ,lintegral_const,one_mul,Measure.restrict_apply_univ,measure_toMeasurable,le_refl]

/-- The uniform parameter in the quantile resampling has the product law
with the original random Brownian code. Its conditional uniformity suffices,
even when the sampled physical area point depends on that parameter. -/
theorem finite_sphere_uniform_parameter_map_code {Ω Y C : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Y] [MeasurableSpace C]
    (P : Measure Ω) [SFinite P] (R : Kernel Ω (I × Y)) [IsMarkovKernel R]
    (hUniform : R.fst = Kernel.const Ω (volume : Measure I))
    (code : Ω → C) (hCode : Measurable code) :
    (P ⊗ₘ R).map (fun w => (code w.1,w.2.1)) =
      (P.map code).prod (volume : Measure I) := by
  let f (w : Ω × (I × Y)) := (code w.1,w.2.1)
  have hf : Measurable f := (hCode.comp measurable_fst).prodMk measurable_snd.fst
  ext s hs
  change (P ⊗ₘ R).map f s = (P.map code).prod (volume : Measure I) s
  rw [Measure.map_apply hf hs,Measure.compProd_apply (hf hs),Measure.prod_apply hs,
    lintegral_map (measurable_measure_prodMk_left hs) hCode]
  congr with ω
  have hSec : MeasurableSet (Prod.mk (code ω) ⁻¹' s) := measurable_prodMk_left hs
  change R ω (Prod.fst ⁻¹' (Prod.mk (code ω) ⁻¹' s)) = _
  rw [← Measure.map_apply measurable_fst hSec,← Kernel.fst_apply,hUniform,Kernel.const_apply]

/-- The projected and raw root estimates use the same conditional area
coupling in (Y.13). The uniform quantile parameter is retained on the joint
sampling space, as is the original physical area sample. -/
theorem finite_sphere_conditional_joint_area_root {Ωs Ys Es : ℕ → Type*}
    [∀ n, MeasurableSpace (Ωs n)] [∀ n, MeasurableSpace (Ys n)]
    [∀ n, StandardBorelSpace (Ys n)] [∀ n, Nonempty (Ys n)]
    [∀ n, MetricSpace (Es n)] [∀ n, SecondCountableTopology (Es n)]
    [∀ n, MeasurableSpace (Es n)] [∀ n, BorelSpace (Es n)]
    (P : ∀ n, Measure (Ωs n)) [∀ n, IsProbabilityMeasure (P n)]
    (ρ : ∀ n, Kernel (Ωs n) (I × Ys n)) [∀ n, IsMarkovKernel (ρ n)]
    (hWeak : WeakInProbabilityToUniform P (fun n => (ρ n).fst))
    (raw trim : ∀ n, Ωs n × Ys n → Es n)
    (z p : ∀ n, Ωs n × I → Es n)
    (hRaw : ∀ n, Measurable (raw n)) (hTrim : ∀ n, Measurable (trim n))
    (hZ : ∀ n, Measurable (z n)) (hP : ∀ n, Measurable (p n))
    (κ : ∀ n, Ωs n → ℝ)
    (hCode : ∀ n ω t, dist (z n (ω,t)) (p n (ω,t)) ≤ κ n ω)
    (hκ : ∀ ε > 0, Tendsto (fun n => P n {ω | ε < κ n ω}) atTop (𝓝 0))
    (hDepth : ∀ ε > 0, Tendsto (fun n => (P n ⊗ₘ ρ n)
      {w | ε < dist (trim n (w.1,w.2.2)) (raw n (w.1,w.2.2))}) atTop (𝓝 0))
    (hNear : ∀ ε > 0, Tendsto (fun n => (P n ⊗ₘ ρ n)
      {w | ε < dist (raw n (w.1,w.2.2)) (z n (w.1,w.2.1))}) atTop (𝓝 0))
    (hMod : ∀ ε > 0, ∀ a : ℝ≥0∞, 0 < a → ∃ δ > 0, ∀ᶠ n in atTop,
      P n {ω | ∃ u v : I, |(u:ℝ)-(v:ℝ)| < δ ∧ ε < dist (p n (ω,u)) (p n (ω,v))} ≤ a) :
    ∃ (R : ∀ n, Kernel (Ωs n) (I × Ys n)) (γ : ∀ n, Kernel (Ωs n) (Es n × Es n)),
      (∀ n, IsMarkovKernel (R n)) ∧ (∀ n, IsMarkovKernel (γ n)) ∧
      (∀ n, (R n).fst = Kernel.const (Ωs n) (volume : Measure I)) ∧
      (∀ n ω, (R n ω).map
        (fun w => (quantile (ρ n).fst ω w.1,w.2)) = ρ n ω) ∧
      (∀ n ω, γ n ω = (R n ω).map (fun w => (trim n (ω,w.2),p n (ω,w.1)))) ∧
      (∀ n ω, (γ n).fst ω = (ρ n ω).map (fun w => trim n (ω,w.2))) ∧
      (∀ n ω, (γ n).snd ω = (volume : Measure I).map (fun t => p n (ω,t))) ∧
      (∀ ε > 0, Tendsto (fun n => (P n ⊗ₘ R n)
        {w | ε < dist (trim n (w.1,w.2.2)) (p n (w.1,w.2.1))}) atTop (𝓝 0)) ∧
      (∀ ε > 0, Tendsto (fun n => (P n ⊗ₘ R n)
        {w | ε < dist (raw n (w.1,w.2.2)) (p n (w.1,w.2.1))}) atTop (𝓝 0)) := by
  obtain ⟨R,hR,hRdef,hRFst,_hRect,hPush,hJoint,_hCdf,hQuant,_hBadMass⟩ := conditional_resampling_convergence P ρ hWeak
  let : ∀ n, IsMarkovKernel (R n) := hR
  choose γ hγ hγMap hγF hγS using fun n => finite_sphere_conditional_area_coupling (ρ n) (trim n) (p n) (hTrim n) (hP n)
  let : ∀ n, IsMarkovKernel (γ n) := hγ
  have hMap n ω : γ n ω = (R n ω).map (fun w => (trim n (ω,w.2),p n (ω,w.1))) := by
    rw [hγMap n ω,hRdef n ω]
  refine ⟨R,γ,hR,hγ,hRFst,hPush,hMap,hγF,hγS,?_⟩
  have hProjected : ∀ ε > 0, Tendsto (fun n => (P n ⊗ₘ R n)
      {w | ε < dist (trim n (w.1,w.2.2)) (p n (w.1,w.2.1))}) atTop (𝓝 0) := by
    intro ε hε
    let a := ε/4
    have ha : 0 < a := div_pos hε (by norm_num)
    let t (n : ℕ) (w : Ωs n × (I × Ys n)) := quantile (ρ n).fst w.1 w.2.1
    let F (n : ℕ) (w : Ωs n × (I × Ys n)) := (w.1,(t n w,w.2.2))
    let A (n : ℕ) (w : Ωs n × (I × Ys n)) := (trim n (w.1,w.2.2),p n (w.1,w.2.1))
    have hF (n : ℕ) : Measurable (F n) :=
      measurable_fst.prodMk (((measurable_quantile (ρ n).fst).comp
        (measurable_fst.prodMk measurable_snd.fst)).prodMk measurable_snd.snd)
    let D₁ (n : ℕ) := {w : Ωs n × (I × Ys n) | a < dist (trim n (w.1,w.2.2)) (raw n (w.1,w.2.2))}
    let D₂ (n : ℕ) := {w : Ωs n × (I × Ys n) | a < dist (raw n (w.1,w.2.2)) (z n (w.1,w.2.1))}
    let D₃ (n : ℕ) := {w : Ωs n × (I × Ys n) | a < κ n w.1}
    let D₄ (n : ℕ) := {w : Ωs n × (I × Ys n) | a < dist (p n (w.1,t n w)) (p n (w.1,w.2.1))}
    let Q (n : ℕ) := P n ⊗ₘ R n
    have hD₁ (n : ℕ) : MeasurableSet (D₁ n) := measurableSet_lt measurable_const
      (((hTrim n).comp (measurable_fst.prodMk measurable_snd.snd)).dist
        ((hRaw n).comp (measurable_fst.prodMk measurable_snd.snd)))
    have hD₂ (n : ℕ) : MeasurableSet (D₂ n) := measurableSet_lt measurable_const
      (((hRaw n).comp (measurable_fst.prodMk measurable_snd.snd)).dist
        ((hZ n).comp (measurable_fst.prodMk measurable_snd.fst)))
    have hOne : Tendsto (fun n => Q n ((F n) ⁻¹' (D₁ n))) atTop (𝓝 0) := by
      refine (hDepth a ha).congr fun n => ?_
      exact by rw [← hJoint n,Measure.map_apply (hF n) (hD₁ n)]
    have hTwo : Tendsto (fun n => Q n ((F n) ⁻¹' (D₂ n))) atTop (𝓝 0) := by
      refine (hNear a ha).congr fun n => ?_
      exact by rw [← hJoint n,Measure.map_apply (hF n) (hD₂ n)]
    have hThree : Tendsto (fun n => Q n (D₃ n)) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hκ a ha)
        (fun _ => bot_le) (fun n => compProd_base_event_le (P n) (R n) {ω | a < κ n ω})
    have hFour : Tendsto (fun n => Q n (D₄ n)) atTop (𝓝 0) := by
      apply tendsto_order.mpr
      refine ⟨fun c hc => (not_lt_of_ge bot_le hc).elim,?_⟩
      intro c hc
      obtain ⟨b,hb,hbc⟩ := exists_between hc
      obtain ⟨δ,hδ,hL⟩ := hMod a ha b hb
      let S (n : ℕ) := {ω | ∃ u v : I, |(u:ℝ)-(v:ℝ)| < δ ∧ a < dist (p n (ω,u)) (p n (ω,v))}
      let B (n : ℕ) := {w : Ωs n × (I × Ys n) | δ ≤ |(t n w:ℝ)-(w.2.1:ℝ)|}
      have hT : Tendsto (fun n => Q n (B n)) atTop (𝓝 0) := hQuant δ hδ
      filter_upwards [hL,hT.eventually (gt_mem_nhds (tsub_pos_of_lt hbc))] with n hL hT
      have hInc : D₄ n ⊆ B n ∪ {w | w.1 ∈ S n} := by
        intro w hw
        by_cases h : δ ≤ |(t n w:ℝ)-(w.2.1:ℝ)|
        · exact Or.inl h
        · exact Or.inr ⟨t n w,w.2.1,lt_of_not_ge h,hw⟩
      calc
        _ ≤ Q n (B n) + Q n {w | w.1 ∈ S n} := (measure_mono hInc).trans (measure_union_le _ _)
        _ ≤ Q n (B n)+b := add_le_add_right ((compProd_base_event_le (P n) (R n) (S n)).trans hL) _
        _ < _ := by
          rw [← tsub_add_cancel_of_le hbc.le]
          exact ENNReal.add_lt_add_right (ne_top_of_lt hbc) hT
    let Bad (n : ℕ) := {p : Es n × Es n | ε < dist p.1 p.2}
    have hSub (n : ℕ) :
        (A n) ⁻¹' (Bad n) ⊆ ((F n) ⁻¹' (D₁ n) ∪ (F n) ⁻¹' (D₂ n)) ∪ (D₃ n ∪ D₄ n) := by
      intro w hw
      by_contra! h
      simp only [mem_union,not_or] at h
      obtain ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩ := h
      have h₁' : dist (trim n (w.1,w.2.2)) (raw n (w.1,w.2.2)) ≤ a := le_of_not_gt h₁
      have h₂' : dist (raw n (w.1,w.2.2)) (z n (w.1,t n w)) ≤ a := le_of_not_gt h₂
      have h₃' : κ n w.1 ≤ a := le_of_not_gt h₃
      have h₄' : dist (p n (w.1,t n w)) (p n (w.1,w.2.1)) ≤ a := le_of_not_gt h₄
      have h := finite_sphere_conditional_root_distance (raw n (w.1,w.2.2)) (trim n (w.1,w.2.2))
        (z n (w.1,t n w)) (p n (w.1,t n w)) (p n (w.1,w.2.1)) (κ n w.1) (hCode n w.1 (t n w))
      have hW : ε < dist (trim n (w.1,w.2.2)) (p n (w.1,w.2.1)) := hw
      dsimp only [a] at h₁' h₂' h₃' h₄'
      linarith only [h,hW,h₁',h₂',h₃',h₄']
    have hBound (n : ℕ) : Q n ((A n) ⁻¹' (Bad n)) ≤
        (Q n ((F n) ⁻¹' (D₁ n))+Q n ((F n) ⁻¹' (D₂ n)))+(Q n (D₃ n)+Q n (D₄ n)) := by
      exact ((measure_mono (hSub n)).trans (measure_union_le _ _)).trans
        (add_le_add (measure_union_le _ _) (measure_union_le _ _))
    change Tendsto (fun n => Q n ((A n) ⁻¹' (Bad n))) atTop (𝓝 0)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ => bot_le) hBound
    simpa only [add_zero] using (hOne.add hTwo).add (hThree.add hFour)

  refine ⟨hProjected,?_⟩
  intro ε hε
  let δ := ε/2
  have hδ : 0 < δ := half_pos hε
  let F (n : ℕ) (w : Ωs n × (I × Ys n)) :=
    (w.1,(quantile (ρ n).fst w.1 w.2.1,w.2.2))
  let D (n : ℕ) := {w : Ωs n × (I × Ys n) |
    δ < dist (trim n (w.1,w.2.2)) (raw n (w.1,w.2.2))}
  let Q (n : ℕ) := P n ⊗ₘ R n
  have hF (n : ℕ) : Measurable (F n) :=
    measurable_fst.prodMk (((measurable_quantile (ρ n).fst).comp
      (measurable_fst.prodMk measurable_snd.fst)).prodMk measurable_snd.snd)
  have hD (n : ℕ) : MeasurableSet (D n) := measurableSet_lt measurable_const
    (((hTrim n).comp (measurable_fst.prodMk measurable_snd.snd)).dist
      ((hRaw n).comp (measurable_fst.prodMk measurable_snd.snd)))
  have hMove : Tendsto (fun n => Q n ((F n) ⁻¹' (D n))) atTop (𝓝 0) := by
    refine (hDepth δ hδ).congr fun n => ?_
    exact by rw [← hJoint n,Measure.map_apply (hF n) (hD n)]
  have hLim := hMove.add (hProjected δ hδ)
  rw [zero_add] at hLim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hLim (fun _ => bot_le) ?_
  intro n
  dsimp only
  refine (measure_mono (t := (F n) ⁻¹' (D n) ∪
      {w | δ < dist (trim n (w.1,w.2.2)) (p n (w.1,w.2.1))}) ?_).trans (measure_union_le _ _)
  intro w hw
  by_contra! h
  simp only [mem_union,not_or] at h
  obtain ⟨h1,h2⟩ := h
  have h1' : dist (trim n (w.1,w.2.2)) (raw n (w.1,w.2.2)) ≤ δ := le_of_not_gt h1
  have h2' : dist (trim n (w.1,w.2.2)) (p n (w.1,w.2.1)) ≤ δ := le_of_not_gt h2
  have hTriangle := dist_triangle (raw n (w.1,w.2.2)) (trim n (w.1,w.2.2)) (p n (w.1,w.2.1))
  rw [dist_comm (raw n (w.1,w.2.2)) (trim n (w.1,w.2.2))] at hTriangle
  change ε < dist (raw n (w.1,w.2.2)) (p n (w.1,w.2.1)) at hw
  dsimp only [δ] at h1' h2'
  linarith only [hw,hTriangle,h1',h2']

/-- Conditional on the actual contour, the same coherent root and area
coupling yields the original Prokhorov bound. -/
theorem finite_sphere_conditional_prokhorov_of_contour_distances {Ωs Ys Es : ℕ → Type*}
    [∀ n, MeasurableSpace (Ωs n)] [∀ n, MeasurableSpace (Ys n)]
    [∀ n, StandardBorelSpace (Ys n)] [∀ n, Nonempty (Ys n)]
    [∀ n, MetricSpace (Es n)] [∀ n, SecondCountableTopology (Es n)]
    [∀ n, MeasurableSpace (Es n)] [∀ n, BorelSpace (Es n)]
    (P : ∀ n, Measure (Ωs n)) [∀ n, IsProbabilityMeasure (P n)]
    (ρ : ∀ n, Kernel (Ωs n) (I × Ys n)) [∀ n, IsMarkovKernel (ρ n)]
    (hWeak : WeakInProbabilityToUniform P (fun n => (ρ n).fst))
    (raw trim : ∀ n, Ωs n × Ys n → Es n)
    (z p : ∀ n, Ωs n × I → Es n)
    (hRaw : ∀ n, Measurable (raw n)) (hTrim : ∀ n, Measurable (trim n))
    (hZ : ∀ n, Measurable (z n)) (hP : ∀ n, Measurable (p n))
    (κ : ∀ n, Ωs n → ℝ)
    (hCode : ∀ n ω t, dist (z n (ω,t)) (p n (ω,t)) ≤ κ n ω)
    (hκ : ∀ ε > 0, Tendsto (fun n => P n {ω | ε < κ n ω}) atTop (𝓝 0))
    (hDepth : ∀ ε > 0, Tendsto (fun n => (P n ⊗ₘ ρ n)
      {w | ε < dist (trim n (w.1,w.2.2)) (raw n (w.1,w.2.2))}) atTop (𝓝 0))
    (hNear : ∀ ε > 0, Tendsto (fun n => (P n ⊗ₘ ρ n)
      {w | ε < dist (raw n (w.1,w.2.2)) (z n (w.1,w.2.1))}) atTop (𝓝 0))
    (hMod : ∀ ε > 0, ∀ a : ℝ≥0∞, 0 < a → ∃ δ > 0, ∀ᶠ n in atTop,
      P n {ω | ∃ u v : I, |(u:ℝ)-(v:ℝ)| < δ ∧ ε < dist (p n (ω,u)) (p n (ω,v))} ≤ a) :
    ∃ γ : ∀ n, Kernel (Ωs n) (Es n × Es n),
      (∀ n, IsMarkovKernel (γ n)) ∧
      (∀ n ω, (γ n).fst ω = (ρ n ω).map (fun w => trim n (ω,w.2))) ∧
      (∀ n ω, (γ n).snd ω = (volume : Measure I).map (fun t => p n (ω,t))) ∧
      (∀ ε > 0, Tendsto (fun n => P n {ω | ε ≤ levyProkhorovDist ((γ n).fst ω) ((γ n).snd ω)})
        atTop (𝓝 0)) := by
  obtain ⟨R,γ,hR,hγ,_hRFst,_hPush,hMap,hγF,hγS,hRoot,_hRawRoot⟩ :=
    finite_sphere_conditional_joint_area_root P ρ hWeak raw trim z p hRaw hTrim hZ hP
      κ hCode hκ hDepth hNear hMod
  let _ : ∀ n, IsMarkovKernel (R n) := hR
  let _ : ∀ n, IsMarkovKernel (γ n) := hγ
  refine ⟨γ,hγ,hγF,hγS,?_⟩
  apply conditional_transport_prokhorov_in_probability P (fun n => (γ n).fst) (fun n => (γ n).snd) γ
    (fun _ => rfl) (fun _ => rfl)
  intro ε hε
  refine (hRoot ε hε).congr fun n => ?_
  have hM : Measurable (fun w : Ωs n × (I × Ys n) =>
      (trim n (w.1,w.2.2),p n (w.1,w.2.1))) :=
    ((hTrim n).comp (measurable_fst.prodMk measurable_snd.snd)).prodMk
      ((hP n).comp (measurable_fst.prodMk measurable_snd.fst))
  have hBad : MeasurableSet {p : Es n × Es n | ε < dist p.1 p.2} :=
    measurableSet_lt measurable_const measurable_dist
  rw [show {w : Ωs n × (I × Ys n) | ε < dist (trim n (w.1,w.2.2)) (p n (w.1,w.2.1))} =
      (fun w => (trim n (w.1,w.2.2),p n (w.1,w.2.1))) ⁻¹'
        {p : Es n × Es n | ε < dist p.1 p.2} from rfl,
    Measure.compProd_apply (hM hBad)]
  congr with ω
  have hMω : Measurable (fun w : I × Ys n => (trim n (ω,w.2),p n (ω,w.1))) :=
    hM.comp measurable_prodMk_left
  rw [hMap n ω,Measure.map_apply hMω hBad]
  rfl

end WP.V5.Brownian
