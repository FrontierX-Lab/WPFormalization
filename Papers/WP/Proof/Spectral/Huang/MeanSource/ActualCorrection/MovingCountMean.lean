import Papers.WP.Proof.Spectral.Huang.MeanSource.ActualCorrection.MovingSmoothMean
import Papers.WP.Proof.Spectral.Huang.LowEnergyTailTransfer.Counter
import Papers.WP.Proof.Spectral.Huang.ActualPrefix.FinitePrefix
import Papers.WP.Proof.Spectral.CriticalMatching.LocalizedLowerCount.SpectralCount
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! The second limit in (K.5), including the full multiplicity and the closed
threshold of the original same-source moving spectral count. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency.types false
universe u v w

namespace WP.V5.Spectral.ActualMeanCorrection

open WP.External CriticalCountProof CriticalMeanProof CriticalMeanSource DetectorProof NormalQuadraticWaist
open WP.V5.Spectral.ActualMovingTests WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next WP.V5.Task2.CriticalMoving.Wrappers
open WP.V5.Stage1.LocalizedLowerCount WP.V5.Spectral.LowEnergyTailTransfer
open WP.External.PlanarJordanGeometry WP.External.PlanarRegionGeometry WP.V5.Spectral.NativeFullAssembly
open Real Filter Polynomial MeasureTheory Set Asymptotics
open scoped _root_.Topology ENNReal

private def movingStep (r d x : ℝ) : ℝ := smoothTransition ((x-r)/d)

private theorem movingStep_smooth (r d : ℝ) : ContDiff ℝ (⊤:ℕ∞) (movingStep r d) :=
  smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)

private theorem movingStep_zero {r d x : ℝ} (hd : 0 < d) (hx : x ≤ r) : movingStep r d x = 0 :=
  smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) hd.le)

private theorem movingStep_one {r d x : ℝ} (hd : 0 < d) (hx : r+d ≤ x) : movingStep r d x = 1 :=
  smoothTransition.one_of_one_le ((le_div_iff₀ hd).mpr (by linarith))

private theorem movingStep_bounds (r d x : ℝ) : 0 ≤ movingStep r d x ∧ movingStep r d x ≤ 1 :=
  ⟨smoothTransition.nonneg _,smoothTransition.le_one _⟩

private theorem inverse_square_prefix (r : ℝ) (hr : 0 < r) :
    IntegrableOn (fun x : ℝ => 1/x^2) (Ioi r) ∧
    (∫ x in Ioi r, 1/x^2) = 1/r := by
  have he (x : ℝ) (_hx : x ∈ Ioi r) : x^(-2:ℝ) = 1/x^2 := by
    rw [show (-2:ℝ) = -(2:ℝ) by norm_num,rpow_neg (hr.trans _hx).le,rpow_two,one_div]
  have hI := integrableOn_Ioi_rpow_of_lt (by norm_num : (-2:ℝ)< -1) hr
  refine ⟨hI.congr_fun he measurableSet_Ioi,?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioi he,integral_Ioi_rpow_of_lt (by norm_num : (-2:ℝ)< -1) hr]
  norm_num [one_div,Real.rpow_neg_one]

private theorem moving_step_integral_bracket (r d : ℝ) (hr : 0 < r) (hd : 0 < d) :
    1/(r+d) ≤ (∫ x in Ioi (0:ℝ), movingStep r d x/x^2) ∧
    (∫ x in Ioi (0:ℝ), movingStep r d x/x^2) ≤ 1/r := by
  let f (x : ℝ) := movingStep r d x/x^2
  have hb (x : ℝ) : 0 ≤ f x ∧ f x ≤ 1/x^2 :=
    ⟨div_nonneg (movingStep_bounds r d x).1 (sq_nonneg x),
      div_le_div_of_nonneg_right (movingStep_bounds r d x).2 (sq_nonneg x)⟩
  have hA := inverse_square_prefix r hr
  have hB := inverse_square_prefix (r+d) (add_pos hr hd)
  have hFI : IntegrableOn f (Ioi r) := by
    apply hA.1.mono'
    · exact ((movingStep_smooth r d).continuous.measurable.div (by fun_prop)).aestronglyMeasurable
    · exact Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs,abs_of_nonneg (hb x).1] using (hb x).2
  have he : ∫ x in Ioi (0:ℝ), f x = ∫ x in Ioi r, f x := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi (Ioi_subset_Ioi hr.le)
    intro x hx
    change movingStep r d x/x^2 = 0
    rw [movingStep_zero hd (le_of_not_gt hx.2),zero_div]
  change 1/(r+d) ≤ (∫ x in Ioi (0:ℝ), f x) ∧ (∫ x in Ioi (0:ℝ), f x) ≤ 1/r
  rw [he]
  constructor
  · calc
      _ = ∫ x in Ioi (r+d), 1/x^2 := hB.2.symm
      _ = ∫ x in Ioi (r+d), f x := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro x hx
        unfold f
        rw [movingStep_one hd (mem_Ioi.mp hx).le]
      _ ≤ _ := setIntegral_mono_set hFI (Eventually.of_forall fun x => (hb x).1)
        (Eventually.of_forall fun _ hx => Ioi_subset_Ioi (le_add_of_nonneg_right hd.le) hx)
  · rw [← hA.2]
    exact setIntegral_mono_on hFI hA.1 measurableSet_Ioi (fun x _ => (hb x).2)

private theorem original_source_count_eq_trace_count {P : PsiTheory}
    {G : WeilPeterssonGeometry.{u,v} P} {H : HyperbolicCurveGeometry.{u,v,w} G}
    (A : HuangCarrierGeometry G H) (B : SourceBundle A.ambient A.complete_domain)
    (W : ClassicalWPSource B) (hG : SourceGraphCertificates W) (Q : SpectralClassicalRegularity W hG)
    (S : SpectralGeometry H) (R : HuangSpectralRealization G H A S) (g n : ℕ)
    (hs : WP.Stable g n) (X : G.Moduli g n (fun _=>0)) (t : ℝ) (ht : t < 1/4) :
    sourcePositiveCount W hG Q g n t X = (huangPositiveCount S X t:ENNReal) := by
  classical
  let hf := R.finite_below g n X t ht
  rw [sourcePositiveCount_of_stable W hG Q g n hs t X]
  change ActualOperator.lowEnergyMeasure (sourceLift W g n hs X).group (hG g n hs X) {e|e.val≤t} = _
  rw [WP.V5.Spectral.FullMultiplicity.actual_lowEnergyMeasure_eq_source S A R B W hG g n hs X,
    source_prefix_as_nat_tsum S X t ht]
  rw [tsum_eq_sum (s := hf.toFinset)]
  · calc
      _ = ∑ _j ∈ hf.toFinset,(1:ENNReal) := by
        apply Finset.sum_congr rfl
        intro j hj
        exact ite_eq_left (hf.mem_toFinset.mp hj)
      _ = _ := by
        simp only [Finset.sum_const,nsmul_eq_mul,mul_one,huangPositiveCount,Nat.card_coe_set_eq,
          Set.ncard_eq_toFinset_card _ hf]
  · intro j hj
    exact ite_eq_right (fun h => hj (hf.mem_toFinset.mpr h))

private theorem moving_trace_step_range {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    {H : HyperbolicCurveGeometry.{u,v,w} G} {A : HuangCarrierGeometry G H}
    (S : SpectralGeometry H) (R : HuangSpectralRealization G H A S) (b : HuangBump)
    {g n : ℕ} (X : G.Moduli g n (fun _=>0)) (c r d : ℝ) (hc : 0 < c) (hr : 0 < r) (hd : 0 < d) :
    let J := exceptionalStatistic S b X (fun x => x*actualMovingTraceXi b (movingStep r d) c x)
    (huangPositiveCount S X (1/4-(r+d)*c^2):ℝ) ≤ J ∧
      J ≤ (huangPositiveCount S X (1/4-r*c^2):ℝ) := by
  let t : ℝ := 1/4-r*c^2
  let u : ℝ := 1/4-(r+d)*c^2
  let ψ (x : ℝ) := x*actualMovingTraceXi b (movingStep r d) c x
  have hc2 := sq_pos_of_pos hc
  have ht : t < 1/4 := sub_lt_self _ (mul_pos hr hc2)
  have hu : u < 1/4 := sub_lt_self _ (mul_pos (add_pos hr hd) hc2)
  have hut : u ≤ t := by dsimp only [t,u]; nlinarith [mul_pos hd hc2]
  have hZero := movingStep_zero (r:=r) (x:=0) hd hr.le
  have he (ell : ℝ) (hp : 0 < ell) (hq : ell < 1/4) :
      ψ (exceptionalMultiplier b ell) = movingStep r d ((1/4-ell)/c^2) :=
    actual_moving_trace_test_eval b _ c ell hZero hp hq
  have hw (ell : ℝ) (hp : 0 < ell) (hq : ell < 1/4) (hel : t < ell) :
      ψ (exceptionalMultiplier b ell) = 0 := by
    rw [he ell hp hq]
    exact movingStep_zero hd ((div_le_iff₀ hc2).mpr (by dsimp only [t] at hel; linarith))
  change (huangPositiveCount S X u:ℝ) ≤ exceptionalStatistic S b X ψ ∧
      exceptionalStatistic S b X ψ ≤ (huangPositiveCount S X t:ℝ)
  rw [exceptionalStatistic_eq_finite_sum S R b X ψ t ht hw]
  classical
  let st := R.finite_below g n X t ht
  let su := R.finite_below g n X u hu
  have hCount (v : ℝ) (hv : v < 1/4) :
      (huangPositiveCount S X v:ℝ) = ∑ _j ∈ (R.finite_below g n X v hv).toFinset, (1:ℝ) := by
    simp only [Finset.sum_const,nsmul_eq_mul,mul_one,huangPositiveCount,Nat.card_coe_set_eq,
      Set.ncard_eq_toFinset_card _ (R.finite_below g n X v hv)]
  have hTerm (j : ℕ) (ell : ℝ) (hj : S.positiveEigenvalue X j = some ell) (hel : ell ≤ t) :
      exceptionalTerm S b X ψ j = movingStep r d ((1/4-ell)/c^2) := by
    have hp := S.positive X j ell hj
    have hq := hel.trans_lt ht
    rw [exceptionalTerm,hj]
    change (if 0 < ell ∧ ell < 1/4 then ψ (exceptionalMultiplier b ell) else 0) = _
    rw [ite_eq_left ⟨hp,hq⟩,he ell hp hq]
  have hSub : su.toFinset ⊆ st.toFinset := by
    intro j hj
    obtain ⟨ell,he,hle⟩ := su.mem_toFinset.mp hj
    exact st.mem_toFinset.mpr ⟨ell,he,hle.trans hut⟩
  constructor
  · rw [hCount u hu]
    calc
      _ = ∑ j ∈ su.toFinset, exceptionalTerm S b X ψ j := by
        apply Finset.sum_congr rfl
        intro j hj
        obtain ⟨ell,hj,hel⟩ := su.mem_toFinset.mp hj
        rw [hTerm j ell hj (hel.trans hut),movingStep_one hd]
        exact (le_div_iff₀ hc2).mpr (by dsimp only [u] at hel; linarith)
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hSub (fun j hj _ => by
        obtain ⟨ell,hj,hel⟩ := st.mem_toFinset.mp hj
        rw [hTerm j ell hj hel]
        exact (movingStep_bounds _ _ _).1)
  · rw [hCount t ht]
    apply Finset.sum_le_sum
    intro j hj
    obtain ⟨ell,hj,hel⟩ := st.mem_toFinset.mp hj
    rw [hTerm j ell hj hel]
    exact (movingStep_bounds _ _ _).2

/-- The second limit in (K.5) for the literal closed spectral prefix with
all positive eigenvalue multiplicities. In particular the ENNReal conclusion
can be applied directly to (K.19)'s same Weil–Petersson count. -/
theorem actual_source_moving_count_mean {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (H : HyperbolicCurveGeometry.{u,v,w} G)
    (A : HuangCarrierGeometry G H) (B : SourceBundle A.ambient A.complete_domain)
    (W : ClassicalWPSource B) (D : ClassicalBorderedWPSource W A.bordered)
    (hG : SourceGraphCertificates W) (Q : SpectralClassicalRegularity W hG)
    (S : SpectralGeometry H) (R : HuangSpectralRealization G H A S) (b : HuangBump)
    (FS : SchulzeExact.NormalSourceFamily) (BG : ∀ s : Waist, CoreGeodesicBackground s)
    (J : PlanarJordanClassics) (PC : PlanarRegionClassics)
    (n : ℕ → ℕ) (hc : Tendsto (fun g => cuspScale g (n g)) atTop (𝓝 0))
    (hPos : ∀ᶠ g in atTop, 0 < cuspScale g (n g))
    (hLog : (fun g : ℕ => log (1/cuspScale g (n g))) =o[atTop] (fun g => log (g:ℝ)))
    (a : ℝ) (ha : 0 < a) :
    (∀ᶠ g in atTop, Integrable (fun X =>
      (sourcePositiveCount W hG Q g (n g) (1/4-a*(cuspScale g (n g))^2) X).toReal)
      (wpProbability G g (n g))) ∧
    Tendsto (fun g => ∫⁻ X : G.Moduli g (n g) (fun _=>0),
      sourcePositiveCount W hG Q g (n g) (1/4-a*(cuspScale g (n g))^2) X
      ∂wpProbability G g (n g)) atTop (𝓝 (ENNReal.ofReal (edgeIntensityConstant/a))) := by
  obtain ⟨d⟩ := ActualSourcePolynomial.actual_source_polynomial_data G H A B W D b
  let c (g : ℕ) := cuspScale g (n g)
  let μ (g : ℕ) := wpProbability G g (n g)
  let N (g : ℕ) := sourcePositiveCount W hG Q g (n g) (1/4-a*c g^2)
  let M (g : ℕ) : ℝ := ∫ X, (N g X).toReal ∂μ g
  let κ := edgeIntensityConstant
  have hκ : 0 ≤ κ := by dsimp only [κ,edgeIntensityConstant]; positivity
  let ψ (r η : ℝ) (g : ℕ) (x : ℝ) := x*actualMovingTraceXi b (movingStep r η) (c g) x
  let E (r η : ℝ) (g : ℕ) := expectedExceptionalStatistic G S b g (n g) (ψ r η g)
  let L (r η : ℝ) := κ*(∫ x in Ioi (0:ℝ), movingStep r η x/x^2)
  have hStep (r η : ℝ) (hr : 0 < r) (hη : 0 < η) :
      (∀ᶠ g in atTop, Integrable (fun X => exceptionalStatistic S b X (ψ r η g)) (μ g)) ∧
      Tendsto (E r η) atTop (𝓝 (L r η)) :=
    actual_source_moving_smooth_spectral_mean G H A B W D S R b d FS BG J PC n hc hPos hLog
      (movingStep r η) (movingStep_smooth r η).contDiffOn r hr
      (fun _ _ ht => movingStep_zero hη ht.le) (Or.inr ⟨r+η,1,fun _ hx => movingStep_one hη hx⟩)
  have hPoint : ∀ᶠ g in atTop, ∀ X,
      N g X = (huangPositiveCount S X (1/4-a*c g^2):ENNReal) := by
    filter_upwards [hPos,eventually_ge_atTop (3:ℕ)] with g hg hg3 X
    have hs : WP.Stable g (n g) := by unfold WP.Stable; omega
    exact original_source_count_eq_trace_count A B W hG Q S R g (n g) hs X _
      (sub_lt_self _ (mul_pos ha (sq_pos_of_pos hg)))
  have hBracket (η : ℝ) (hη : 0 < η) (hηa : η < a) :
      ∀ᶠ g in atTop, Integrable (fun X => (N g X).toReal) (μ g) ∧
      E a η g ≤ M g ∧ M g ≤ E (a-η) η g := by
    have hr := sub_pos.mpr hηa
    have hAdd : a-η+η=a := sub_add_cancel a η
    filter_upwards [(hStep a η ha hη).1,(hStep (a-η) η hr hη).1,hPoint,hPos] with g hiLo hiHi hp hcg
    have hBelow (X : G.Moduli g (n g) (fun _=>0)) :
        exceptionalStatistic S b X (ψ a η g) ≤ (N g X).toReal := by
      rw [hp X,ENNReal.toReal_natCast]
      exact (moving_trace_step_range S R b X (c g) a η hcg ha hη).2
    have hAbove (X : G.Moduli g (n g) (fun _=>0)) :
        (N g X).toReal ≤ exceptionalStatistic S b X (ψ (a-η) η g) := by
      rw [hp X,ENNReal.toReal_natCast]
      convert (moving_trace_step_range S R b X (c g) (a-η) η hcg hr hη).1 using 2
      rw [hAdd]
    have hI : Integrable (fun X => (N g X).toReal) (μ g) := by
      apply hiHi.mono' (sourcePositiveCount_measurable W hG Q g (n g) _).ennreal_toReal.aestronglyMeasurable
      exact Eventually.of_forall fun X => by
        rw [Real.norm_eq_abs,abs_of_nonneg ENNReal.toReal_nonneg]
        exact hAbove X
    exact ⟨hI,integral_mono hiLo hI hBelow,integral_mono hI hiHi hAbove⟩
  have hInt := (hBracket (a/2) (by positivity) (by linarith)).mono (fun _ h => h.1)
  have hLeft (η : ℝ) (hη : 0 < η) : κ/(a+η) ≤ L a η := by
    simpa only [L,one_div,div_eq_mul_inv,one_mul] using
      mul_le_mul_of_nonneg_left (moving_step_integral_bracket a η ha hη).1 hκ
  have hRight (η : ℝ) (hη : 0 < η) (hηa : η < a) : L (a-η) η ≤ κ/(a-η) := by
    simpa only [L,one_div,div_eq_mul_inv,one_mul] using
      mul_le_mul_of_nonneg_left (moving_step_integral_bracket (a-η) η (sub_pos.mpr hηa) hη).2 hκ
  have hLeftCont : Tendsto (fun η : ℝ => κ/(a+η)) (𝓝[>] (0:ℝ)) (𝓝 (κ/a)) := by
    have hCont : ContinuousAt (fun η : ℝ => κ/(a+η)) 0 := by
      exact continuousAt_const.div (by fun_prop) (by simpa only [add_zero] using ha.ne')
    simpa only [add_zero] using hCont.tendsto.mono_left nhdsWithin_le_nhds
  have hRightCont : Tendsto (fun η : ℝ => κ/(a-η)) (𝓝[>] (0:ℝ)) (𝓝 (κ/a)) := by
    have hCont : ContinuousAt (fun η : ℝ => κ/(a-η)) 0 := by
      exact continuousAt_const.div (by fun_prop) (by simpa only [sub_zero] using ha.ne')
    simpa only [sub_zero] using hCont.tendsto.mono_left nhdsWithin_le_nhds
  have hηPos : ∀ᶠ η : ℝ in 𝓝[>] (0:ℝ), 0 < η := self_mem_nhdsWithin
  have hηSmall : ∀ᶠ η : ℝ in 𝓝[>] (0:ℝ), η < a :=
    nhdsWithin_le_nhds (Iio_mem_nhds ha)
  have hM : Tendsto M atTop (𝓝 (κ/a)) := by
    apply tendsto_order.mpr
    constructor
    · intro z hz
      have h : ∀ᶠ η in 𝓝[>] (0:ℝ), 0 < η ∧ η < a ∧ z < κ/(a+η) :=
        hηPos.and (hηSmall.and (hLeftCont.eventually (lt_mem_nhds hz)))
      obtain ⟨η,hη,hηa,hzη⟩ := h.exists
      filter_upwards [hBracket η hη hηa,(hStep a η ha hη).2.eventually
        (lt_mem_nhds (hzη.trans_le (hLeft η hη)))] with g hb hg
      exact hg.trans_le hb.2.1
    · intro z hz
      have h : ∀ᶠ η in 𝓝[>] (0:ℝ), 0 < η ∧ η < a ∧ κ/(a-η) < z :=
        hηPos.and (hηSmall.and (hRightCont.eventually (gt_mem_nhds hz)))
      obtain ⟨η,hη,hηa,hzη⟩ := h.exists
      filter_upwards [hBracket η hη hηa,(hStep (a-η) η (sub_pos.mpr hηa) hη).2.eventually
        (gt_mem_nhds ((hRight η hη hηa).trans_lt hzη))] with g hb hg
      exact hb.2.2.trans_lt hg
  refine ⟨hInt,?_⟩
  apply ((ENNReal.continuous_ofReal.tendsto (κ/a)).comp hM).congr'
  filter_upwards [hInt,hPoint] with g hg hp
  change ENNReal.ofReal (∫ X, (N g X).toReal ∂μ g) = ∫⁻ X, N g X ∂μ g
  rw [ofReal_integral_eq_lintegral_ofReal hg (Eventually.of_forall fun _ => ENNReal.toReal_nonneg)]
  apply lintegral_congr_ae
  exact Eventually.of_forall fun X => ENNReal.ofReal_toReal (by rw [hp X]; exact ENNReal.natCast_ne_top _)

end WP.V5.Spectral.ActualMeanCorrection
