import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualRadialFromGPLaws

/-! The exponent conclusion of Corollary 21.2 on the original full-area
surfaces. Two deterministic continuity radii suffice, so the continuous
radial density of the limiting plane is unnecessary for this conclusion. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
open MeasureTheory Set Filter Metric WP.V5.MeasuredGeometry
open scoped UpperHalfPlane MatrixGroups ENNReal NNReal Topology

namespace WP.V5.Brownian

open TangentCoding WP.Geometry.HyperbolicModel

private theorem exists_plane_continuity_radius
    (μ : Measure NonnegativeProperPlanePaths) [IsProbabilityMeasure μ]
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    ∃ r ∈ Ioo a b, ∀ᵐ w ∂μ, planeSphereArea w r = 0 := by
  have hSubset : Ioo a b ⊆ Ioi (0 : ℝ) := fun _ hr => ha.trans_lt hr.1
  have hDom : (volume : Measure ℝ).restrict (Ioo a b) ≤ volume.restrict (Ioi 0) :=
    Measure.restrict_mono hSubset le_rfl
  have hAE := ae_mono hDom (ae_positive_radius_planeSphereArea_zero μ)
  have hMem : ∀ᵐ r ∂(volume : Measure ℝ).restrict (Ioo a b), r ∈ Ioo a b :=
    ae_restrict_mem measurableSet_Ioo
  have hNonzero : (volume : Measure ℝ).restrict (Ioo a b) ≠ 0 := by
    intro hZero
    have h := congrArg (fun m : Measure ℝ => m univ) hZero
    rw [Measure.restrict_apply_univ, Real.volume_Ioo] at h
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne' (by simpa using h)
  let _ : NeBot (ae ((volume : Measure ℝ).restrict (Ioo a b))) := ae_neBot.mpr hNonzero
  obtain ⟨r, hr, hNull⟩ := (hMem.and hAE).exists
  exact ⟨r, hr, hNull⟩

/-- The quartic logarithmic area exponent of the original uncut WP
surface follows from its actual weak local GP limit. Radial Fubini is
applied to the natural Lebesgue volume of that same coded limit. -/
theorem actual_brownian_plane_exponent_of_borel_localGP_laws
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, ProbabilityMeasure (Ω n)) (μ : ProbabilityMeasure NonnegativeProperPlanePaths)
    (Γ : ∀ n, Ω n → Subgroup SL(2,ℝ))
    [∀ n ω, DiscreteTopology (Γ n ω)] [∀ n ω, IsCancelSMul (Γ n ω) ℍ]
    (o : ∀ n ω, OrbitSurface (Γ n ω))
    (L : ℕ → ℝ) (hL : ∀ n, 0 < L n) (hScale : Tendsto L atTop atTop)
    (hRaw : ∀ n, Measurable (fun ω => toProperGP (scaledFullAreaProper (Γ n ω) (o n ω) (L n) (hL n))))
    (hWeak : Tendsto (fun n => (P n).map (fun ω =>
      toProperGP (scaledFullAreaProper (Γ n ω) (o n ω) (L n) (hL n)))) atTop
      (𝓝 (μ.map (fun w => toProperGP (labelledPlane w.val))))) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n => (P n).toMeasure
      {ω | ε ≤ |Real.log (OrbitSurface.area (Γ n ω) (closedBall (o n ω) (L n))).toReal /
        Real.log (L n) - 4|}) atTop (𝓝 0) := by
  let _ : MetricSpace ProperGP := properGPClassMetric
  let X (n : ℕ) (ω : Ω n) := scaledFullAreaProper (Γ n ω) (o n ω) (L n) (hL n)
  let Y (w : NonnegativeProperPlanePaths) := labelledPlane w.val
  have hLimitClass : Measurable (fun w => toProperGP (Y w)) :=
    continuous_properGHPToGP.measurable.comp measurable_nonnegative_labelledPlane_proper
  let mass (r : ℝ) (n : ℕ) (ω : Ω n) :=
    (OrbitSurface.area (Γ n ω) (closedBall (o n ω) (L n * r))).toReal
  have hMassPos (r : ℝ) (hr : 0 < r) (n : ℕ) (ω : Ω n) : 0 < mass r n ω :=
    ENNReal.toReal_pos (OrbitSurface.area_closedBall_pos _ _ (mul_pos (hL n) hr)).ne'
      (OrbitSurface.area_closedBall_ne_top _ _ _)
  have hAtRadius (r : ℝ) (hr : 0 < r) (hNull : ∀ᵐ w ∂μ.toMeasure, planeSphereArea w r = 0) :
      ∀ ε : ℝ, 0 < ε → Tendsto (fun n => (P n).toMeasure
        {ω | ε ≤ |Real.log (mass r n ω) / Real.log (L n) - 4|}) atTop (𝓝 0) := by
    let r₀ : ℝ≥0 := ⟨r,hr.le⟩
    let f (n : ℕ) (ω : Ω n) := mass r n ω / (vWP * (L n)^4)
    let g (w : NonnegativeProperPlanePaths) := (planeClosedBallArea w r).toReal
    have hMeas (n : ℕ) : Measurable (mass r n) :=
      measurable_actual_ball_mass_of_borel_localGP (Γ n) (o n) (L n) (hL n) (hRaw n) r₀
    have hf (n : ℕ) : Measurable (f n) := (hMeas n).div_const _
    have hg : Measurable g := ENNReal.measurable_toReal.comp
      (Measurable.of_uncurry_right (f := planeClosedBallArea) measurable_planeClosedBallArea)
    have hFinite := WP.Probability.probability_tendsto_of_sequential_readout_on_source P
      (fun n ω => toProperGP (X n ω)) f hRaw hf (fun _ => univ)
      (by simpa only [compl_univ,measure_empty] using tendsto_const_nhds (x := (0:ℝ≥0∞)))
      μ (fun w => toProperGP (Y w)) g hLimitClass hg hWeak (by
        filter_upwards [hNull] with w hw
        intro k _ sample _ hClass
        have hGP : Tendsto (fun j => localGP (X (k j) (sample j)) (Y w)) atTop (𝓝 0) := by
          apply (tendsto_iff_dist_tendsto_zero.mp hClass).congr
          intro j
          change localGPDistance (toProperGP (X (k j) (sample j))) (toProperGP (Y w)) = _
          exact ProperGPSupport.properGP_representative_inf_eq _ _
        have h := proper_ball_mass_tendsto_of_localGP
          (fun j => X (k j) (sample j)) (Y w) hGP r₀ hr hw
        apply h.congr
        intro j
        exact (scaledFullAreaProper_ball_mass (Γ (k j) (sample j)) (o (k j) (sample j))
          (L (k j)) (hL (k j)) r₀).trans
          (OrbitSurface.fullAreaProfile_apply (Γ (k j) (sample j)) (o (k j) (sample j))
            (L (k j)) vWP r₀))
    have hLaw : WP.Probability.LawConverges (fun n => (P n).toMeasure) f μ.toMeasure g :=
      (WP.Probability.lawConverges_iff_tendstoInDistribution
        (fun n => (P n).toMeasure) f μ.toMeasure g (fun n => (hf n).aemeasurable) hg.aemeasurable).mpr
        ⟨fun n => (hf n).aemeasurable,hg.aemeasurable,hFinite⟩
    exact volume_log_exponent (fun n => (P n).toMeasure) μ.toMeasure (mass r) g
      (fun n => (hMeas n).aemeasurable) hg.aemeasurable
      (Eventually.of_forall fun n => ae_of_all _ (hMassPos r hr n))
      (ae_of_all _ fun w => labelledPlane_closedBall_area_pos w.val hr)
      L hScale vWP AnalyticClosure.actual_vWP_pos hLaw
  obtain ⟨a, ha, hNullA⟩ := exists_plane_continuity_radius μ.toMeasure (a := 0) (b := 1)
    le_rfl zero_lt_one
  obtain ⟨b, hb, hNullB⟩ := exists_plane_continuity_radius μ.toMeasure (a := 1) (b := 2)
    zero_le_one (by norm_num)
  intro ε hε
  let event (r : ℝ) (n : ℕ) := {ω : Ω n | ε ≤ |Real.log (mass r n ω) / Real.log (L n) - 4|}
  suffices h : Tendsto (fun n => (P n).toMeasure (event 1 n)) atTop (𝓝 0) by
    simpa only [event,mass,mul_one] using h
  have hSum : Tendsto (fun n => (P n).toMeasure (event a n) + (P n).toMeasure (event b n)) atTop (𝓝 0) :=
    by simpa only [add_zero] using (hAtRadius a ha.1 hNullA ε hε).add (hAtRadius b
      (zero_lt_one.trans hb.1) hNullB ε hε)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hSum
    (Eventually.of_forall fun _ => bot_le)
  filter_upwards [hScale.eventually_gt_atTop 1] with n hn
  suffices hSub : event 1 n ⊆ event a n ∪ event b n from
    (measure_mono hSub).trans (measure_union_le _ _)
  have hMono (ω : Ω n) {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
      Real.log (mass x n ω) / Real.log (L n) ≤ Real.log (mass y n ω) / Real.log (L n) := by
    have hLe : mass x n ω ≤ mass y n ω :=
      ENNReal.toReal_mono (OrbitSurface.area_closedBall_ne_top _ _ _)
        (measure_mono (closedBall_subset_closedBall (mul_le_mul_of_nonneg_left hxy (hL n).le)))
    exact div_le_div_of_nonneg_right (Real.log_le_log (hMassPos x hx n ω) hLe) (Real.log_pos hn).le
  intro ω hω
  by_contra! hOutside
  simp only [mem_union, event, mem_ofPred_eq, not_or, not_le] at hOutside
  have hLeft := (abs_lt.mp hOutside.1).1
  have hRight := (abs_lt.mp hOutside.2).2
  change ε ≤ |Real.log (mass 1 n ω) / Real.log (L n) - 4| at hω
  exact (not_lt_of_ge hω) (abs_lt.mpr
    ⟨hLeft.trans_le (sub_le_sub_right (hMono ω ha.1 ha.2.le) _),
      (sub_le_sub_right (hMono ω zero_lt_one hb.1.le) _).trans_lt hRight⟩)

end WP.V5.Brownian
