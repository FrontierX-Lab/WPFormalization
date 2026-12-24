import Papers.WP.Proof.Spectral.FixedEnergy.SublinearExceptionalMean
import Papers.WP.Proof.Spectral.Huang.PhysicalEnergy.ContinuousTransfer

/-! Compact continuous tests on the full multiplier ray. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency.types false

universe u v w

namespace WP.V5.Spectral.NormalSourceMean
open WP.External WP.V5.Local.WPSource CriticalCountProof CriticalMeanProof CriticalMeanSource
open PhysicalEnergy PositiveDensityRadon Set Filter MeasureTheory Real
open scoped _root_.Topology CompactlySupported ENNReal

/-- An expected-mean version of the compact test smoothing argument.
A single nonnegative smooth cutoff controls the approximation error
uniformly along the sequence. -/
theorem continuous_ray_mean_from_smooth {P : PsiTheory}
    {G : WeilPeterssonGeometry.{u,v} P} {H : HyperbolicCurveGeometry.{u,v,w} G}
    {A : HuangCarrierGeometry G H}
    (S : SpectralGeometry H) (R : HuangSpectralRealization G H A S)
    (b : HuangBump) (g n : ℕ → ℕ) (d : ℕ → ℝ)
    (hpos : ∀ᶠ i in atTop, 0 ≤ d i)
    (μ : Measure AboveOne) [IsLocallyFiniteMeasure μ]
    (hSmooth : ∀ phi : SmoothRayTest,
      (∀ᶠ i in atTop, Integrable (fun X : G.Moduli (g i) (n i) (fun _ => 0) =>
        exceptionalStatistic S b X phi / d i) (wpProbability G (g i) (n i))) ∧
      Tendsto (fun i => ∫ X, exceptionalStatistic S b X phi / d i ∂wpProbability G (g i) (n i))
        atTop (𝓝 (∫ x : AboveOne, phi x ∂μ)))
    (f : C_c(AboveOne,ℝ)) :
    (∀ᶠ i in atTop, Integrable (fun X : G.Moduli (g i) (n i) (fun _ => 0) =>
      exceptionalStatistic S b X (rayZeroExtend f) / d i) (wpProbability G (g i) (n i))) ∧
    Tendsto (fun i => ∫ X, exceptionalStatistic S b X (rayZeroExtend f) / d i ∂wpProbability G (g i) (n i))
      atTop (𝓝 (∫ x : AboveOne, f x ∂μ)) := by
  obtain ⟨chi,hchi,hprod,hApprox⟩ := continuous_ray_test_smooth_weighted_approximation f
  let mχ : ℝ := ∫ x : AboveOne, chi x ∂μ
  have hmχ : 0 ≤ mχ := integral_nonneg (fun x : AboveOne => (hchi x).1)
  let Z := fun (i : ℕ) (X : G.Moduli (g i) (n i) (fun _ => 0)) =>
    exceptionalStatistic S b X (rayZeroExtend f) / d i
  let Zχ := fun (i : ℕ) (X : G.Moduli (g i) (n i) (fun _ => 0)) =>
    exceptionalStatistic S b X chi / d i
  have hχBound : ∀ᶠ i in atTop, (∫ X, Zχ i X ∂wpProbability G (g i) (n i)) ≤ mχ + 1 :=
    ((hSmooth chi).2.eventually (eventually_lt_nhds (show mχ < mχ + 1 by linarith))).mono
      (fun _ h => h.le)
  have hpoint (i : ℕ) (X : G.Moduli (g i) (n i) (fun _ => 0))
      (hi : 0 ≤ d i) (e : ℝ) (phi : SmoothRayTest)
      (hphi : ∀ x : ℝ, |phi x - rayZeroExtend f x| ≤ e * chi x) :
      |Z i X - exceptionalStatistic S b X phi / d i| ≤ e * Zχ i X := by
    rw [← sub_div, abs_div, abs_of_nonneg hi, abs_sub_comm]
    exact (div_le_div_of_nonneg_right
      (spectral_weighted_approximation_bound S R b X chi (rayZeroExtend f) phi e hprod hphi)
      hi).trans_eq (mul_div_assoc _ _ _)
  have hI : ∀ᶠ i in atTop, Integrable (Z i) (wpProbability G (g i) (n i)) := by
    obtain ⟨phi,hphi⟩ := hApprox 1 zero_lt_one
    filter_upwards [hpos,(hSmooth phi).1,(hSmooth chi).1] with i hdi hiPhi hiChi
    apply (hiPhi.abs.add hiChi.abs).mono'
    · exact ((actual_exceptional_statistic_measurable S b (g i) (n i) (rayZeroExtend f)
        (rayZeroExtend_smooth_domain_properties f).1.measurable).div_const (d i)).aestronglyMeasurable
    · apply ae_of_all
      intro X
      let y := exceptionalStatistic S b X phi / d i
      have h := hpoint i X hdi 1 phi hphi
      have h' := abs_sub_le (Z i X) y 0
      dsimp only [Pi.add_apply, Pi.abs_apply]
      rw [Real.norm_eq_abs]
      simp only [sub_zero] at h'
      linarith only [h',h,le_abs_self (Zχ i X)]
  refine ⟨hI, ?_⟩
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let e := ε / (4 * (mχ + 1))
  have he : 0 < e := by dsimp only [e]; positivity
  have heb : e * (mχ + 1) = ε / 4 := by
    dsimp only [e]
    field_simp [show mχ + 1 ≠ 0 by positivity]
  obtain ⟨phi,hphi⟩ := hApprox e he
  let Y := fun (i : ℕ) (X : G.Moduli (g i) (n i) (fun _ => 0)) =>
    exceptionalStatistic S b X phi / d i
  have hCmp : ∀ᶠ i in atTop,
      |(∫ X, Z i X ∂wpProbability G (g i) (n i)) -
        (∫ X, Y i X ∂wpProbability G (g i) (n i))| ≤ ε / 4 := by
    filter_upwards [hI,hpos,(hSmooth phi).1,(hSmooth chi).1,hχBound] with i hi hdi hiy hiχ hiχBound
    rw [← integral_sub hi hiy, ← heb]
    calc
      _ ≤ ∫ X, |Z i X - Y i X| ∂wpProbability G (g i) (n i) := by
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
          (μ := wpProbability G (g i) (n i)) (fun X => Z i X - Y i X)
      _ ≤ ∫ X, e * Zχ i X ∂wpProbability G (g i) (n i) :=
        integral_mono (hi.sub hiy).abs (hiχ.const_mul e) fun X => hpoint i X hdi e phi hphi
      _ ≤ _ := by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hiχBound he.le
  have hLim := (Metric.tendsto_nhds.mp (hSmooth phi).2) (ε/4) (by positivity)
  have hV := continuous_measure_weighted_approximation μ f chi phi e hphi
  have hv : e * mχ ≤ ε / 4 := by
    rw [← heb]
    exact mul_le_mul_of_nonneg_left (by linarith) he.le
  filter_upwards [hCmp,hLim] with i hi hlim
  rw [Real.dist_eq] at hlim ⊢
  have hmid := abs_sub_le (∫ X, Z i X ∂wpProbability G (g i) (n i))
    (∫ X,Y i X ∂wpProbability G (g i) (n i)) (∫ x : AboveOne,f x ∂μ)
  have hlast := abs_sub_le (∫ X,Y i X ∂wpProbability G (g i) (n i))
    (∫ x : AboveOne,phi x ∂μ) (∫ x : AboveOne,f x ∂μ)
  exact hmid.trans_lt (by dsimp only [mχ] at hv; linarith only [hi,hlim,hlast,hV,hv,hε])

/-- The genuine unweighted exceptional mean converges against every
compact continuous multiplier test. -/
theorem sublinear_exceptional_continuous_mean {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (H : HyperbolicCurveGeometry.{u,v,w} G)
    (A : HuangCarrierGeometry G H)
    (B : WP.V5.Local.Joint.SourceBundle A.ambient A.complete_domain) (W : ClassicalWPSource B)
    (D : WP.V5.Local.BorderedSource.ClassicalBorderedWPSource W A.bordered)
    (S : SpectralGeometry H) (R : HuangSpectralRealization G H A S)
    (b : HuangBump) (d : HuangPolynomialData G H A b) (V : ActualExceptionalRealization G H A b)
    (g n : ℕ → ℕ) (hg : Tendsto g atTop atTop) (hn : Tendsto n atTop atTop)
    (hτ : Tendsto (fun i => (g i : ℝ) / (n i + 1 : ℝ)) atTop atTop)
    (f : C_c(AboveOne,ℝ)) :
    (∀ᶠ i in atTop, Integrable (fun X : G.Moduli (g i) (n i) (fun _ => 0) =>
      exceptionalStatistic S b X (rayZeroExtend f) / ((n i : ℝ)^2 / g i))
      (wpProbability G (g i) (n i))) ∧
    Tendsto (fun i => ∫ X, exceptionalStatistic S b X (rayZeroExtend f) /
      ((n i : ℝ)^2 / g i) ∂wpProbability G (g i) (n i))
      atTop (𝓝 (∫ x : AboveOne, f x ∂((2:ℝ≥0∞)⁻¹ • V.eta))) := by
  let : IsLocallyFiniteMeasure V.eta := V.locallyFinite
  let : IsLocallyFiniteMeasure ((2:ℝ≥0∞)⁻¹ • V.eta) :=
    ⟨fun x => by
      obtain ⟨o,hxo,ho,hfinite⟩ := V.eta.exists_isOpen_measure_lt_top x
      refine ⟨o, ho.mem_nhds hxo, ?_⟩
      rw [Measure.smul_apply, smul_eq_mul]
      exact ENNReal.mul_lt_top (by norm_num) hfinite⟩
  apply continuous_ray_mean_from_smooth S R b g n
    (fun i => (n i : ℝ)^2 / g i) (Eventually.of_forall (fun _ => by positivity))
    ((2:ℝ≥0∞)⁻¹ • V.eta) _ f
  intro phi
  exact sublinear_exceptional_smooth_mean G H A B W D S R b d V g n hg hn hτ phi
    ⟨phi.contDiff,phi.hasCompactSupport,phi.tsupport_subset⟩

end WP.V5.Spectral.NormalSourceMean
