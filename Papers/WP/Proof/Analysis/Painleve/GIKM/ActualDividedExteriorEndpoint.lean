import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualDividedContourReconstruction
import Papers.WP.Proof.Analysis.Painleve.GIKM.LocalStraightCauchyEndpoint

/-! Endpoint control for the two full original exterior Cauchy integrals. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex Filter Matrix MeasureTheory Metric Set PainleveKapaevActual PainleveCauchyActual
open scoped Topology

/-- Each full exterior integral grows slower than a pole at its literal matching-circle
endpoint, in the original affine spectral chart. -/
theorem tendsto_mul_actualDividedExteriorCauchy_at_endpoint_chart {a ρ : ℝ}
    (h : KapaevMixedContourScale a ρ) {x : ℂ} (hx : x ∈ actualKapaevRegularSet 0)
    (hZero : actualCyclicStokesJump 0 x = 1) (upper : Bool) (i j : Fin 2) :
    let l := a * ρ / 2
    let φ := actualExteriorHolomorphicChart a upper
    Tendsto (fun w : ℂ => (w - (l : ℂ)) * actualDividedExteriorCauchy a ρ x upper i j (φ w))
      (𝓝[{w : ℂ | w.im ≠ 0}] (l : ℂ)) (𝓝 0) := by
  classical
  let l := a * ρ / 2
  let φ := actualExteriorHolomorphicChart a upper
  let g := actualExteriorAdditiveEntry a x upper i j
  let F (w : ℂ) := actualDividedSaddleBranch a x (if upper then -2 else 2) (φ w) i j -
    actualDividedSaddleBranch a x (if upper then -1 else 3) (φ w) i j
  have hl : 0 < l := half_pos (mul_pos h.positiveScale h.positiveRadius)
  have hShift : φ (l : ℂ) + 2 * (a : ℂ) ∈ slitPlane := by
    right
    have hs := mul_pos (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)) hl
    change (actualExteriorHolomorphicChart a upper (l : ℂ) + 2 * (a : ℂ)).im ≠ 0
    rw [actualExteriorHolomorphicChart_real]
    cases upper <;> simp [kapaevPhysicalUpperRay, kapaevPhysicalLowerRay, add_im, mul_im, hs.ne']
  have hPhi : AnalyticAt ℂ φ (l : ℂ) := actualExteriorHolomorphicChart_analytic a upper _
  have hBranch (k : ℤ) :
      AnalyticAt ℂ (fun w => actualDividedSaddleBranch a x k (φ w) i j) (l : ℂ) := by
    exact (analyticAt_pi_iff.mp
      (analyticAt_pi_iff.mp (actualDividedSaddleBranch_analyticAt hx k hShift) i) j).comp hPhi
  have hF : AnalyticAt ℂ F (l : ℂ) := (hBranch _).sub (hBranch _)
  have hTrace (t : ℝ) : g t = F (t : ℂ) := by
    dsimp only [g, F, φ, actualExteriorAdditiveEntry]
    rw [actualExteriorHolomorphicChart_real]
    cases upper <;> rfl
  obtain ⟨R, hR, hA⟩ := eventually_nhds_iff_ball.mp hF.eventually_analyticAt
  let r := R / 2
  let b := l + r / 2
  let f := (ball (l : ℂ) R).piecewise F (fun _ => 0)
  have hr : 0 < r := half_pos hR
  have hrR : r < R := half_lt_self hR
  have hb : l < b := by dsimp [b]; linarith
  have hCont : ContinuousOn F (ball (l : ℂ) R) :=
    fun z hz => (hA z hz).continuousAt.continuousWithinAt
  have hfm : Measurable f :=
    hCont.measurable_piecewise continuous_const.continuousOn measurableSet_ball
  have hf : AnalyticOnNhd ℂ f (ball (l : ℂ) R) := by
    intro z hz
    apply (hA z hz).congr
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    exact (piecewise_eq_of_mem _ _ _ hw).symm
  have hArc (t : ℝ) (ht : t ∈ Icc l b) : (t : ℂ) ∈ ball (l : ℂ) r := by
    rw [mem_ball, dist_eq_norm, ← ofReal_sub, norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr ht.1)]
    dsimp [b] at ht
    linarith only [hr, ht.2]
  have hG : IntegrableOn g (Ici l) :=
    actual_divided_exterior_jump_integrableOn h.positiveScale hl hx hZero upper i j
  have hFar : IntegrableOn g (Ioi b) := hG.mono_set fun t ht => (hb.trans ht).le
  let K := {z : ℂ | z.im = 0 ∧ b ≤ z.re}
  have hK : IsClosed K := (isClosed_eq continuous_im continuous_const).inter
    (isClosed_le continuous_const continuous_re)
  have hSupport : ∀ᵐ t : ℝ ∂((volume : Measure ℝ).restrict (Ioi b)), (t : ℂ) ∈ K := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioi (a := b))]
      with t ht
    exact ⟨ofReal_im t, by simpa only [ofReal_re] using ht.le⟩
  have hNot : (l : ℂ) ∉ K := by
    intro hk
    exact hb.not_ge (by simpa only [ofReal_re] using hk.2)
  let H := offContourCauchyIntegral (volume.restrict (Ioi b)) Complex.ofReal g
  have hH : AnalyticAt ℂ H (l : ℂ) :=
    offContourCauchyIntegral_analytic continuous_ofReal.measurable hFar hK hSupport _ hNot
  have hSrc := tendsto_mul_straightCauchy_at_endpoint hb (Or.inl rfl) hArc hrR hfm hf
  have hId : Tendsto (fun z : ℂ => z) (𝓝 (l : ℂ)) (𝓝 (l : ℂ)) := tendsto_id
  have hZ : Tendsto (fun z : ℂ => z - (l : ℂ)) (𝓝 (l : ℂ)) (𝓝 0) := by
    simpa only [sub_self] using hId.sub_const (l : ℂ)
  have hTail := (hZ.mul hH.continuousAt.tendsto).mono_left
    (nhdsWithin_le_nhds (s := {z : ℂ | z.im ≠ 0}))
  rw [zero_mul] at hTail
  have hTot := (hSrc.add hTail).const_mul ((2 * (Real.pi : ℂ) * I)⁻¹)
  rw [add_zero, mul_zero] at hTot
  apply hTot.congr'
  filter_upwards [self_mem_nhdsWithin (s := {z : ℂ | z.im ≠ 0})] with z hz
  have hMem : (Icc l b)ᶜ ∩ Ici l = Ioi b := by
    ext t
    simp only [mem_inter_iff, mem_compl_iff, mem_Icc, mem_Ici, mem_Ioi]
    constructor
    · exact fun ⟨hn, ht⟩ => lt_of_not_ge fun htb => hn ⟨ht, htb⟩
    · exact fun ht => ⟨fun htb => ht.not_ge htb.2, (hb.trans ht).le⟩
  have hSplit := integral_add_compl (measurableSet_Icc (a := l) (b := b))
    (halfLine_integrable_div_off_real hG hz)
  rw [Measure.restrict_restrict_of_subset Icc_subset_Ici_self,
    Measure.restrict_restrict measurableSet_Icc.compl, hMem] at hSplit
  have hCut : (∫ t in Icc l b, f (t : ℂ) / ((t : ℂ) - z)) =
      ∫ t in Icc l b, g t / ((t : ℂ) - z) := by
    apply setIntegral_congr_fun measurableSet_Icc
    intro t ht
    have ht' := ball_subset_ball hrR.le (hArc t ht)
    simp only [f, piecewise_eq_of_mem _ _ _ ht', hTrace t]
  rw [actualDividedExteriorCauchy_eq_chart, actualExteriorHolomorphicInverse_chart]
  change _ * ((z - (l : ℂ)) * _ + (z - (l : ℂ)) * H z) = (z - (l : ℂ)) * (_ * _)
  change (∫ t in Icc l b, g t / ((t : ℂ) - z)) + H z = _ at hSplit
  rw [hCut, ← mul_add, hSplit]
  ring

/-- The same endpoint bound holds in the physical spectral coordinate on the original dense set. -/
theorem tendsto_mul_actualDividedExteriorCauchy_at_endpoint {a ρ : ℝ}
    (h : KapaevMixedContourScale a ρ) {x : ℂ} (hx : x ∈ actualKapaevRegularSet 0)
    (hZero : actualCyclicStokesJump 0 x = 1) (upper : Bool) (i j : Fin 2) :
    let p := actualExteriorHolomorphicChart a upper ((a * ρ / 2 : ℝ) : ℂ)
    Tendsto (fun z : ℂ => (z - p) * actualDividedExteriorCauchy a ρ x upper i j z)
      (𝓝[actualDividedOffSupport a ρ] p) (𝓝 0) := by
  let l := a * ρ / 2
  let φ := actualExteriorHolomorphicChart a upper
  let ψ := actualExteriorHolomorphicInverse a upper
  let p := φ (l : ℂ)
  let U := actualDividedOffSupport a ρ
  have hp : ψ p = (l : ℂ) := actualExteriorHolomorphicInverse_chart a upper _
  have hl : 0 < l := half_pos (mul_pos h.positiveScale h.positiveRadius)
  have hψ := (actualExteriorHolomorphicInverse_analytic a upper p).continuousAt
  have hT : Tendsto ψ (𝓝[U] p) (𝓝 (l : ℂ)) := by
    have ht : Tendsto ψ (𝓝 p) (𝓝 (ψ p)) := hψ.tendsto
    rw [hp] at ht
    exact ht.mono_left nhdsWithin_le_nhds
  have hNear : ∀ᶠ z in 𝓝[U] p, 0 < (ψ z).re := by
    have hPos : (0 : ℝ) < (l : ℂ).re := by rwa [ofReal_re]
    exact (continuous_re.tendsto _ |>.comp hT).eventually (Ioi_mem_nhds hPos)
  have hN : ∀ᶠ z in 𝓝[U] p, (ψ z).im ≠ 0 := by
    filter_upwards [hNear, self_mem_nhdsWithin] with z hz hzU
    intro he
    have hReal : ((ψ z).re : ℂ) = ψ z := Complex.ext (by simp) (by simp [he])
    have hE : φ ((ψ z).re : ℂ) = z := by
      rw [hReal]
      exact actualExteriorHolomorphicChart_inverse a upper _
    have hRay := actualExteriorHolomorphicChart_real a (ψ z).re upper
    apply actualDividedOffSupport_off_spectral hzU
    rw [← hE]
    change actualExteriorHolomorphicChart a upper ((ψ z).re : ℂ) ∈
      kapaevDeformedSpectralContour a
    rw [hRay]
    have hs := mul_pos (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)) hz
    cases upper
    · apply Or.inr
      change (kapaevPhysicalLowerRay a (ψ z).re).im ≤ 0 ∧
        Real.sqrt 3 * ((kapaevPhysicalLowerRay a (ψ z).re).re + 2 * a) -
          (kapaevPhysicalLowerRay a (ψ z).re).im = 0
      refine ⟨by simpa [kapaevPhysicalLowerRay] using (neg_nonpos.mpr hs.le), ?_⟩
      simp [kapaevPhysicalLowerRay]
      ring
    · apply Or.inl
      apply Or.inr
      change 0 ≤ (kapaevPhysicalUpperRay a (ψ z).re).im ∧
        Real.sqrt 3 * ((kapaevPhysicalUpperRay a (ψ z).re).re + 2 * a) +
          (kapaevPhysicalUpperRay a (ψ z).re).im = 0
      refine ⟨by simpa [kapaevPhysicalUpperRay] using hs.le, ?_⟩
      simp [kapaevPhysicalUpperRay]
      ring
  have hΨ : Tendsto ψ (𝓝[U] p) (𝓝[{w : ℂ | w.im ≠ 0}] (l : ℂ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hT, hN⟩
  have hChartLimit : Tendsto
      (fun w : ℂ => (w - (l : ℂ)) * actualDividedExteriorCauchy a ρ x upper i j (φ w))
      (𝓝[{w : ℂ | w.im ≠ 0}] (l : ℂ)) (𝓝 0) :=
    tendsto_mul_actualDividedExteriorCauchy_at_endpoint_chart h hx hZero upper i j
  have hLimit := (hChartLimit.comp hΨ).const_mul (actualExteriorDirection upper)
  rw [mul_zero] at hLimit
  apply hLimit.congr
  intro z
  have hChart : φ (ψ z) = z := actualExteriorHolomorphicChart_inverse a upper z
  have hDiff : actualExteriorDirection upper * (ψ z - (l : ℂ)) = z - p := calc
    _ = φ (ψ z) - p := by dsimp [p, φ, actualExteriorHolomorphicChart]; ring
    _ = _ := by rw [hChart]
  change actualExteriorDirection upper *
      ((ψ z - (l : ℂ)) * actualDividedExteriorCauchy a ρ x upper i j (φ (ψ z))) = _
  rw [hChart, ← mul_assoc, hDiff]

end WP.Analysis.PainleveKapaevSaddleActual
