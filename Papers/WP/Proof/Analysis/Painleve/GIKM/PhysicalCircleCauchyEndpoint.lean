import Papers.WP.Proof.Analysis.Painleve.GIKM.PhysicalCircleCauchyArcParameter
import Papers.WP.Proof.Analysis.Painleve.GIKM.LocalCurvedCauchyEndpointDensity

/-! The full normalized circle Cauchy integral at a piecewise analytic density break. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.Analysis.PainleveCauchyActual

open AddCircle Complex Filter MeasureTheory Metric Set
open scoped Interval Topology

private instance : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩

private theorem integrable_circle_oriented_lift {c : ℂ} {R : ℝ} (hR : 0 ≤ R)
    {f : AddCircle (1 : ℝ) → ℂ} (hf : Integrable f haarAddCircle) (q : ℝ) :
    IntegrableOn (fun t : ℝ => deriv (physicalCircleArc c R) (t : ℂ) * f (t : AddCircle (1 : ℝ)))
      (Icc (q - 1 / 2) (q + 1 / 2)) := by
  have hf' := integrableOn_physicalCircleAngularLift hf (q - 1 / 2)
  rw [show q - 1 / 2 + 1 = q + 1 / 2 by ring] at hf'
  have hD : Continuous (fun t : ℝ => deriv (physicalCircleArc c R) (t : ℂ)) := by
    simp_rw [(physicalCircleArc_hasDerivAt c R _).deriv]
    unfold physicalCircleArc cauchyFactor
    fun_prop
  refine (hf'.norm.const_mul (‖cauchyFactor‖ * R)).mono'
    (hD.aestronglyMeasurable.mul hf'.aestronglyMeasurable) (.of_forall fun t => ?_)
  change ‖deriv (physicalCircleArc c R) (t : ℂ) * f (t : AddCircle (1 : ℝ))‖ ≤ _
  rw [norm_mul, (physicalCircleArc_hasDerivAt c R _).deriv, norm_mul,
    norm_physicalCircleArc_real_shift c hR]

set_option maxHeartbeats 1150000 in -- Two local germs and a compact remainder are assembled.
/-- The full original circle transform is slower than a pole at a point
where its density has analytic branches on the two adjacent arcs. -/
theorem tendsto_mul_physicalCircleCauchy_at_piecewise_analytic_point
    {c : ℂ} {R : ℝ} (hR : 0 < R) (q : ℝ) {f : AddCircle (1 : ℝ) → ℂ}
    (hf : Integrable f haarAddCircle) {A B : ℂ → ℂ}
    (hA : AnalyticAt ℂ A (physicalCircleArc c R (q : ℂ)))
    (hB : AnalyticAt ℂ B (physicalCircleArc c R (q : ℂ)))
    (hTrace : ∀ᶠ t : ℝ in 𝓝 q,
      (t < q → f (t : AddCircle (1 : ℝ)) = A (physicalCircleArc c R (t : ℂ))) ∧
      (q < t → f (t : AddCircle (1 : ℝ)) = B (physicalCircleArc c R (t : ℂ)))) :
    let p := physicalCircleArc c R (q : ℂ)
    Tendsto (fun z : ℂ => (z - p) * physicalCircleCauchy c R f z) (𝓝[(sphere c R)ᶜ] p) (𝓝 0) := by
  classical
  let φ := physicalCircleArc c R
  let p := φ (q : ℂ)
  let k := deriv φ (q : ℂ)
  let l := q - 1 / 2
  let r := q + 1 / 2
  let J := Icc l r
  let U := (sphere c R)ᶜ
  let μ := (volume : Measure ℝ).restrict J
  let g (t : ℝ) := deriv φ (t : ℂ) * f (t : AddCircle (1 : ℝ))
  let G (right : Bool) := if right then B else A
  have hG (right : Bool) : AnalyticAt ℂ (G right) p := by
    cases right <;> assumption
  have hφ : AnalyticAt ℂ φ (q : ℂ) := physicalCircleArc_analytic c R _
  have hφC : Continuous φ := by unfold φ physicalCircleArc; fun_prop
  have hk : k ≠ 0 := physicalCircleArc_deriv_ne_zero c hR.ne' _
  obtain ⟨R₀, hR₀, hBoth⟩ := eventually_nhds_iff_ball.mp
    ((hG false).eventually_analyticAt.and (hG true).eventually_analyticAt)
  let r₀ := R₀ / 2
  have hr₀ : 0 < r₀ := half_pos hR₀
  have hr₀R : r₀ < R₀ := half_lt_self hR₀
  let F (right : Bool) := (ball p R₀).piecewise (G right) (fun _ => 0)
  have hA' (right : Bool) (w : ℂ) (hw : w ∈ ball p R₀) : AnalyticAt ℂ (G right) w := by
    cases right
    · exact (hBoth w hw).1
    · exact (hBoth w hw).2
  have hF (right : Bool) : AnalyticOnNhd ℂ (F right) (ball p R₀) := by
    intro w hw
    apply (hA' right w hw).congr
    filter_upwards [isOpen_ball.mem_nhds hw] with v hv
    exact (piecewise_eq_of_mem _ _ _ hv).symm
  have hFM (right : Bool) : Measurable (F right) := by
    have hh : ContinuousOn (G right) (ball p R₀) :=
      fun w hw => (hA' right w hw).continuousAt.continuousWithinAt
    exact hh.measurable_piecewise continuous_const.continuousOn measurableSet_ball
  obtain ⟨δ, hδ, hδA, hδCut⟩ := exists_ball_dslope_div_mem_slitPlane hφ hk
  have hBnear : ∀ᶠ w in 𝓝 (q : ℂ), w ∈ ball (q : ℂ) δ := ball_mem_nhds _ hδ
  have hFnear : ∀ᶠ w in 𝓝 (q : ℂ), φ w ∈ ball p r₀ :=
    hφ.continuousAt.preimage_mem_nhds (ball_mem_nhds p hr₀)
  obtain ⟨d, hd, hD⟩ := eventually_nhds_iff_ball.mp (hBnear.and hFnear)
  obtain ⟨e, he, hE⟩ := eventually_nhds_iff_ball.mp hTrace
  let s := min (d / 2) (min (e / 2) (1 / 4))
  have hs : 0 < s := lt_min (half_pos hd) (lt_min (half_pos he) (by norm_num))
  have hsD : s < d := (min_le_left (d / 2) _).trans_lt (half_lt_self hd)
  have hsE : s < e := (min_le_right (d / 2) _).trans_lt
    ((min_le_left (e / 2) _).trans_lt (half_lt_self he))
  have hsQ : s ≤ 1 / 4 := (min_le_right (d / 2) _).trans (min_le_right (e / 2) (1 / 4))
  have hsL : l < q - s := by dsimp [l]; linarith only [hsQ]
  have hsR : q + s < r := by dsimp [r]; linarith only [hsQ]
  have hqL : q - s < q := by linarith only [hs]
  have hqR : q < q + s := by linarith only [hs]
  let S := Ioo (q - s) (q + s)
  have hSJ : S ⊆ J := fun t ht => ⟨(hsL.trans ht.1).le, (ht.2.trans hsR).le⟩
  have hParam (t : ℝ) (ht : t ∈ Icc (q - s) (q + s)) :
      (t : ℂ) ∈ ball (q : ℂ) δ ∧ φ (t : ℂ) ∈ ball p r₀ ∧ t ∈ ball q e := by
    have hDist : dist t q ≤ s := by
      rw [Real.dist_eq, abs_le]
      exact ⟨by linarith only [ht.1], by linarith only [ht.2]⟩
    have hCd : dist (t : ℂ) (q : ℂ) = dist t q := by
      rw [dist_eq_norm, ← ofReal_sub, norm_real, Real.norm_eq_abs, Real.dist_eq]
    have hD' := hD _ (mem_ball.mpr (hCd ▸ hDist.trans_lt hsD))
    exact ⟨hD'.1, hD'.2, mem_ball.mpr (hDist.trans_lt hsE)⟩
  have hL (t : ℝ) (ht : t ∈ [[q - s, q]]) :=
    hParam t ⟨(uIcc_of_le hqL.le ▸ ht).1, (uIcc_of_le hqL.le ▸ ht).2.trans hqR.le⟩
  have hR' (t : ℝ) (ht : t ∈ [[q, q + s]]) :=
    hParam t ⟨hqL.le.trans (uIcc_of_le hqR.le ▸ ht).1, (uIcc_of_le hqR.le ▸ ht).2⟩
  have hqδ := (hD _ (mem_ball_self hd)).1
  let Cleft (w : ℂ) := ∫ t in q-s..q,
    deriv φ (t : ℂ) * F false (φ (t : ℂ)) / (φ (t : ℂ) - φ w)
  let Cright (w : ℂ) := ∫ t in q..q+s,
    deriv φ (t : ℂ) * F true (φ (t : ℂ)) / (φ (t : ℂ) - φ w)
  have hCutLeft : Tendsto (fun w : ℂ => (w - (q : ℂ)) * Cleft w)
      (𝓝[{w : ℂ | w.im ≠ 0}] (q : ℂ)) (𝓝 0) :=
    tendsto_mul_localCurvedActualCauchy_endpoint isOpen_ball hδA.differentiableOn hφC.measurable
      hqL (Or.inr rfl) (fun t ht => (hL t ht).1) (fun t ht => (hL t ht).2.1) hr₀R
      (hFM false) (hF false)
      (slitPlane_ne_zero (hδCut _ (hL _ left_mem_uIcc).1 _ hqδ))
      (slitPlane_ne_zero (hδCut _ (hL _ right_mem_uIcc).1 _ hqδ))
      (hBnear.mono fun w hw t ht => hδCut _ hw _ (hL t ht).1)
  have hCutRight : Tendsto (fun w : ℂ => (w - (q : ℂ)) * Cright w)
      (𝓝[{w : ℂ | w.im ≠ 0}] (q : ℂ)) (𝓝 0) :=
    tendsto_mul_localCurvedActualCauchy_endpoint isOpen_ball hδA.differentiableOn hφC.measurable
      hqR (Or.inl rfl) (fun t ht => (hR' t ht).1) (fun t ht => (hR' t ht).2.1) hr₀R
      (hFM true) (hF true)
      (slitPlane_ne_zero (hδCut _ (hR' _ left_mem_uIcc).1 _ hqδ))
      (slitPlane_ne_zero (hδCut _ (hR' _ right_mem_uIcc).1 _ hqδ))
      (hBnear.mono fun w hw t ht => hδCut _ hw _ (hR' t ht).1)
  obtain ⟨ψ, hψ, hInv, hRec⟩ := exists_physicalCircleArc_inverse c hR.ne' q
  have hψp : ψ p = (q : ℂ) := hInv.eq_of_nhds
  have hψT : Tendsto ψ (𝓝[U] p) (𝓝 (q : ℂ)) := by
    rw [← hψp]
    exact hψ.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hψS : Tendsto ψ (𝓝[U] p) (𝓝[{w : ℂ | w.im ≠ 0}] (q : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hψT, ?_⟩
    have hEq : ∀ᶠ z in 𝓝 p, φ (ψ z) = z := hRec
    filter_upwards [hEq.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z hz hzU
    intro he
    have hReal : ((ψ z).re : ℂ) = ψ z := Complex.ext (by simp) (by simp [he])
    apply hzU
    rw [mem_sphere, dist_eq_norm, ← hz, ← hReal]
    exact norm_physicalCircleArc_real_shift _ hR.le _
  let D := Sᶜ ∩ J
  let K := (fun t : ℝ => φ (t : ℂ)) '' D
  let C := offContourCauchyIntegral (volume.restrict D) (fun t : ℝ => φ (t : ℂ)) g
  have hDClosed : IsClosed D := isOpen_Ioo.isClosed_compl.inter isClosed_Icc
  have hK : IsClosed K := ((isCompact_Icc.inter_left isOpen_Ioo.isClosed_compl).image
    (hφC.comp continuous_ofReal)).isClosed
  have hKp : p ∉ K := by
    rintro ⟨t, ht, h⟩
    have htq := physicalCircleArc_eq_center_in_unit_interval c hR.ne' ht.2 h
    subst t
    exact ht.1 ⟨hqL, hqR⟩
  have hSup : ∀ᵐ (t : ℝ) ∂((volume : Measure ℝ).restrict D), φ (t : ℂ) ∈ K := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) hDClosed.measurableSet] with t ht
    exact ⟨t, ht, rfl⟩
  have hg : IntegrableOn g J := integrable_circle_oriented_lift hR.le hf q
  have hC : AnalyticAt ℂ C p :=
    offContourCauchyIntegral_analytic (hφC.comp continuous_ofReal).measurable
      (hg.mono_set inter_subset_right) hK hSup _ hKp
  have hChord : Tendsto (dslope φ (q : ℂ) ∘ ψ) (𝓝[U] p)
      (𝓝 (dslope φ (q : ℂ) (q : ℂ))) :=
    ((continuousAt_dslope_same.mpr hφ.differentiableAt).tendsto).comp hψT
  have hNearCut := hChord.mul ((hCutLeft.add hCutRight).comp hψS)
  simp only [add_zero, mul_zero] at hNearCut
  have hId : Tendsto (fun z : ℂ => z) (𝓝 p) (𝓝 p) := tendsto_id
  have hTail : Tendsto (fun z : ℂ => (z - p) * C z) (𝓝[U] p) (𝓝 0) := by
    simpa only [sub_self, zero_mul] using
      ((hId.sub_const p).mul hC.continuousAt.tendsto).mono_left (nhdsWithin_le_nhds (s := U))
  have hAll := (hNearCut.add hTail).const_mul cauchyFactor⁻¹
  simp only [add_zero, mul_zero] at hAll
  apply hAll.congr'
  have hEq : ∀ᶠ z in 𝓝 p, φ (ψ z) = z := hRec
  filter_upwards [hEq.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z hz hzU
  let d₁ := |‖z - c‖ - R|
  have hd₁ : 0 < d₁ := by
    apply abs_pos.mpr
    intro he
    exact hzU (mem_sphere.mpr ((dist_eq_norm z c).trans (sub_eq_zero.mp he)))
  have hLower (t : ℝ) : d₁ ≤ ‖φ (t : ℂ) - z‖ := by
    have hD := abs_norm_sub_norm_le (z - c) (φ (t : ℂ) - c)
    rw [norm_physicalCircleArc_real_shift c hR.le, sub_sub_sub_cancel_right] at hD
    simpa only [d₁, norm_sub_rev (φ (t : ℂ)) z] using hD
  have hInvMeas : Continuous (fun t : ℝ => (φ (t : ℂ) - z)⁻¹) :=
    ((hφC.comp continuous_ofReal).sub continuous_const).inv₀
      fun t => norm_pos_iff.mp (hd₁.trans_le (hLower t))
  have hInt : Integrable (fun t => g t / (φ (t : ℂ) - z)) μ := by
    refine (hg.norm.div_const d₁).mono' ?_ (.of_forall fun t => ?_)
    · simpa only [div_eq_mul_inv, Pi.mul_def] using
        hg.aestronglyMeasurable.mul hInvMeas.aestronglyMeasurable
    · rw [norm_div]
      exact div_le_div_of_nonneg_left (norm_nonneg _) hd₁ (hLower t)
  have hParts := integral_add_compl (measurableSet_Ioo (a := q - s) (b := q + s)) hInt
  rw [Measure.restrict_restrict_of_subset hSJ, Measure.restrict_restrict measurableSet_Ioo.compl]
    at hParts
  change (∫ t in S, g t / (φ (t : ℂ) - z)) + C z = ∫ t, g t / (φ (t : ℂ) - z) ∂μ at hParts
  have hInterval (a b : ℝ) (hab : a ≤ b) (hIJ : Ioc a b ⊆ J) :
      IntervalIntegrable (fun t => g t / (φ (t : ℂ) - z)) volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
      (IntegrableOn.mono_set (t := J) hInt hIJ)
  have hL' : Cleft (ψ z) = ∫ t in q-s..q, g t / (φ (t : ℂ) - z) := by
    dsimp only [Cleft]
    rw [intervalIntegral.integral_of_le hqL.le, intervalIntegral.integral_of_le hqL.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro t ht
    have hLoc := hL t (uIcc_of_le hqL.le ▸ Ioo_subset_Icc_self ht)
    have hB' := ball_subset_ball hr₀R.le hLoc.2.1
    have hTrace' : f (t : AddCircle (1 : ℝ)) = A (φ (t : ℂ)) :=
      (hE t hLoc.2.2).1 ht.2
    simp only [hz, F, piecewise_eq_of_mem _ _ _ hB', G, Bool.false_eq_true, ↓reduceIte, g, hTrace']
  have hR'' : Cright (ψ z) = ∫ t in q..q+s, g t / (φ (t : ℂ) - z) := by
    dsimp only [Cright]
    rw [intervalIntegral.integral_of_le hqR.le, intervalIntegral.integral_of_le hqR.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro t ht
    have hLoc := hR' t (uIcc_of_le hqR.le ▸ Ioo_subset_Icc_self ht)
    have hB' := ball_subset_ball hr₀R.le hLoc.2.1
    have hTrace' : f (t : AddCircle (1 : ℝ)) = B (φ (t : ℂ)) :=
      (hE t hLoc.2.2).2 ht.1
    simp only [hz, F, piecewise_eq_of_mem _ _ _ hB', G, ↓reduceIte, g, hTrace']
  have hCut : Cleft (ψ z) + Cright (ψ z) = ∫ t in S, g t / (φ (t : ℂ) - z) := by
    have hIL := hInterval _ _ hqL.le fun t ht =>
      ⟨(hsL.trans ht.1).le, ht.2.trans (hqR.trans hsR).le⟩
    have hIR := hInterval _ _ hqR.le fun t ht =>
      ⟨(hsL.trans (hqL.trans ht.1)).le, ht.2.trans hsR.le⟩
    rw [hL', hR'', intervalIntegral.integral_add_adjacent_intervals hIL hIR,
      intervalIntegral.integral_of_le (hqL.trans hqR).le, integral_Ioc_eq_integral_Ioo]
  have hCircleEq : physicalCircleCauchy c R f z =
      cauchyFactor⁻¹ * ∫ t, g t / (φ (t : ℂ) - z) ∂μ := by
    rw [physicalCircleCauchy_eq_intervalIntegral c R l, show l + 1 = r by dsimp [l, r]; ring,
      intervalIntegral.integral_of_le (by dsimp [l, r]; linarith),
      ← integral_Icc_eq_integral_Ioc]
  have hChordEq : dslope φ (q : ℂ) (ψ z) * (ψ z - (q : ℂ)) = z - p := calc
    _ = (ψ z - (q : ℂ)) • dslope φ (q : ℂ) (ψ z) := by rw [smul_eq_mul, mul_comm]
    _ = _ := by rw [sub_smul_dslope, hz]
  change cauchyFactor⁻¹ * (dslope φ (q : ℂ) (ψ z) *
      ((ψ z - (q : ℂ)) * Cleft (ψ z) + (ψ z - (q : ℂ)) * Cright (ψ z)) + (z - p) * C z) = _
  rw [← mul_add, ← mul_assoc, hChordEq, hCut, ← mul_add, hParts, hCircleEq]
  ring

end WP.Analysis.PainleveCauchyActual
