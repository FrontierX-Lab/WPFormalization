import Papers.WP.Proof.Spectral.FixedEnergy.RareDeficitTrace
import Papers.WP.Proof.Spectral.FixedEnergy.DisjointWaistMoments
import Papers.WP.Proof.Spectral.Hecke.Scalar.TailInverse

/-! Closed physical prefix means, including the expected-count part of
the fixed-window rare law (16.7). -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency.types false

universe u v w
namespace WP.V5.Stage1.FixedEnergy
open WP WP.External WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next
open WP.V5.Spectral WP.V5.Spectral.CriticalCountProof WP.V5.Spectral.CriticalMeanProof
open WP.V5.Spectral.FullMultiplicity WP.V5.Spectral.NativeFullAssembly
open WP.External.PlanarJordanGeometry WP.External.PlanarRegionGeometry
open WP.V5.Stage1.PantsEnergy WP.V5.Spectral.FunnelEnergyProof
open Set Filter MeasureTheory Real
open scoped _root_.Topology CompactlySupported ENNReal

/-- The physical subquarter spectrum has compact closed energy prefixes. -/
theorem physical_lowEnergy_prefix_isCompact (t : ActualOperator.LowEnergy) : IsCompact (Iic t) := by
  rw [Subtype.isCompact_iff]
  have he : (fun e : ActualOperator.LowEnergy => e.val) '' Iic t = Icc 0 t.val := by
    ext e
    constructor
    · rintro ⟨a,ha,rfl⟩
      exact ⟨a.property.1,ha⟩
    · rintro ⟨he0,het⟩
      exact ⟨⟨e,he0,het.trans_lt t.property.2⟩,het,rfl⟩
  rw [he]
  exact isCompact_Icc

/-- Exact integrated waist density at the physical prefix cutoff. -/
theorem fixed_energy_prefix_mass_eq (F : ActualFunnelFamily) (t : ActualOperator.LowEnergy) :
    (fixedEnergyLimitMeasure F (Iic t)).toReal =
      edgeIntensityConstant * (2 * (cosh ((energyHomeomorph.symm t : ℝ) / 2) - 1)) := by
  let s : ℝ := energyHomeomorph.symm t
  have hs : 0 ≤ s := (energyHomeomorph.symm t).property
  rw [fixedEnergyLimitMeasure_prefix, ENNReal.toReal_ofReal]
  · rw [← intervalIntegral.integral_of_le hs]
    have hd (x : ℝ) : HasDerivAt (fun y => (2 * cosh (y / 2)) / (8 * Real.pi^2))
        (sinh (x/2) / (8 * Real.pi^2)) x := by
      convert (((hasDerivAt_cosh (x/2)).comp x ((hasDerivAt_id x).div_const 2)).const_mul 2).div_const
        (8 * Real.pi^2) using 1
      · rfl
      · ring
    have hc : Continuous (fun x : ℝ => sinh (x / 2) / (8 * Real.pi ^ 2)) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) (hc.intervalIntegrable _ _)]
    norm_num [edgeIntensityConstant]
    ring
  · apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    exact div_nonneg (sinh_nonneg_iff.mpr (div_nonneg hy.1.le (by norm_num))) (by positivity)

/-- Prefix mass of the limit measure has no discontinuities inside the
actual physical low-energy interval. -/
theorem fixed_energy_prefix_mass_continuous (F : ActualFunnelFamily) :
    Continuous (fun t : ActualOperator.LowEnergy => (fixedEnergyLimitMeasure F (Iic t)).toReal) := by
  simp_rw [fixed_energy_prefix_mass_eq]
  have h : Continuous (fun t : ActualOperator.LowEnergy => (energyHomeomorph.symm t : ℝ)) :=
    continuous_subtype_val.comp energyHomeomorph.symm.continuous
  fun_prop

private def prefixRamp (a b : ActualOperator.LowEnergy) (hab : a < b) :
    C_c(ActualOperator.LowEnergy,ℝ) :=
  fixedPhysicalDeficitTest
    (fun d => min 1 (max 0 ((d - (1/4 - b.val)) / (b.val - a.val))))
    (by fun_prop) (1/4-b.val) (sub_pos.mpr b.property.2)
    (by
      intro d _ hd
      have hnonpos : (d - (1/4 - b.val)) / (b.val - a.val) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hd.le) (sub_nonneg.mpr hab.le)
      rw [max_eq_left hnonpos, min_eq_right (by norm_num)])

private lemma prefixRamp_eval (a b : ActualOperator.LowEnergy) (hab : a < b) (x : ActualOperator.LowEnergy) :
    prefixRamp a b hab x = min 1 (max 0 ((b.val-x.val) / (b.val-a.val))) := by
  change min 1 (max 0 ((1/4 - x.val - (1/4 - b.val)) / (b.val-a.val))) = _
  rw [show 1/4 - x.val - (1/4 - b.val)=b.val-x.val by ring]

private theorem prefixRamp_bounds (a b : ActualOperator.LowEnergy) (hab : a < b)
    (x : ActualOperator.LowEnergy) :
    (Iic a).indicator (fun _ : ActualOperator.LowEnergy => (1:ℝ)) x ≤ prefixRamp a b hab x ∧
    prefixRamp a b hab x ≤ (Iic b).indicator (fun _ : ActualOperator.LowEnergy => (1:ℝ)) x := by
  rw [prefixRamp_eval]
  constructor
  · by_cases hx : x ≤ a
    · rw [indicator_of_mem (show x ∈ Iic a from hx)]
      have h : 1 ≤ (b.val-x.val)/(b.val-a.val) :=
        (le_div_iff₀ (sub_pos.mpr (show a.val < b.val from hab))).mpr (by have h' : x.val ≤ a.val := hx; linarith)
      rw [min_eq_left (h.trans (le_max_right _ _))]
    · rw [indicator_of_notMem (show x ∉ Iic a from hx)]
      exact le_min (by norm_num) (le_max_left _ _)
  · by_cases hx : x ≤ b
    · rw [indicator_of_mem (show x ∈ Iic b from hx)]
      exact min_le_left _ _
    · rw [indicator_of_notMem (show x ∉ Iic b from hx)]
      have h : (b.val-x.val)/(b.val-a.val) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_not_ge hx)) (sub_nonneg.mpr hab.le)
      rw [max_eq_left h, min_eq_right (by norm_num)]

private theorem prefixRamp_integral_bounds (a b : ActualOperator.LowEnergy) (hab : a < b)
    (μ : Measure ActualOperator.LowEnergy) (hμ : μ (Iic b) ≠ ⊤) :
    (μ (Iic a)).toReal ≤ (∫ x, prefixRamp a b hab x ∂μ) ∧
      (∫ x, prefixRamp a b hab x ∂μ) ≤ (μ (Iic b)).toReal := by
  let fa := (Iic a).indicator (fun _ : ActualOperator.LowEnergy => (1:ℝ))
  let fb := (Iic b).indicator (fun _ : ActualOperator.LowEnergy => (1:ℝ))
  have hfa : Integrable fa μ := by
    apply (integrable_indicator_iff measurableSet_Iic).mpr
    exact integrableOn_const (ne_top_of_le_ne_top hμ (measure_mono (Iic_subset_Iic.mpr hab.le)))
  have hfb : Integrable fb μ := by
    apply (integrable_indicator_iff measurableSet_Iic).mpr
    exact integrableOn_const hμ
  have hfi : Integrable (prefixRamp a b hab) μ := by
    apply hfb.mono' (prefixRamp a b hab).continuous.aestronglyMeasurable
    apply ae_of_all
    intro x
    have hh : 0 ≤ fa x := by dsimp only [fa]; exact indicator_nonneg (fun _ _ => zero_le_one) _
    change ‖prefixRamp a b hab x‖ ≤ fb x
    rw [Real.norm_eq_abs, abs_of_nonneg (hh.trans (prefixRamp_bounds a b hab x).1)]
    exact (prefixRamp_bounds a b hab x).2
  have hA : (∫ x,fa x ∂μ)=(μ (Iic a)).toReal := by
    dsimp only [fa]
    rw [integral_indicator measurableSet_Iic,integral_const,measureReal_restrict_apply_univ,smul_eq_mul,mul_one]
    rfl
  have hB : (∫ x,fb x ∂μ)=(μ (Iic b)).toReal := by
    dsimp only [fb]
    rw [integral_indicator measurableSet_Iic,integral_const,measureReal_restrict_apply_univ,smul_eq_mul,mul_one]
    rfl
  rw [←hA, ←hB]
  exact ⟨integral_mono hfa hfi fun x => (prefixRamp_bounds a b hab x).1,
    integral_mono hfi hfb fun x => (prefixRamp_bounds a b hab x).2⟩

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P} {H : HyperbolicCurveGeometry.{u,v,w} G}
  {A : HuangCarrierGeometry G H} {B : SourceBundle A.ambient A.complete_domain}
  (W : ClassicalWPSource B) (hGraph : Wrappers.SourceGraphCertificates W)

/-- The count of positive eigenvalues in the compact closed prefix of the
actual positive spectrum, including multiplicities. -/
def actualPositiveEnergyPrefixCount {g n : ℕ} (X : G.Moduli g n (fun _ => 0))
    (t : ActualOperator.LowEnergy) : ℝ :=
  if hs : Stable g n then
    (ActualOperator.lowEnergyMeasure (Wrappers.sourceLift W g n hs X).group (hGraph g n hs X) (Iic t)).toReal
  else 0

private theorem source_prefix_eq_count (S : SpectralGeometry H) (R : HuangSpectralRealization G H A S)
    {g n : ℕ} (X : G.Moduli g n (fun _ => 0)) (t : ActualOperator.LowEnergy) :
    sourceEnergyMeasure S X (Iic t) = (huangPositiveCount S X t.val : ℝ≥0∞) := by
  classical
  let K := {j : SubquarterIndex S X | indexEnergy S X j ∈ Iic t}
  let Q := {j : ℕ | ∃ ell : ℝ, S.positiveEigenvalue X j = some ell ∧ ell ≤ t.val}
  have hK : K.Finite := compact_source_indices_finite S A R X (Iic t) (physical_lowEnergy_prefix_isCompact t)
  have hQ : Q.Finite := R.finite_below g n X t.val t.property.2
  have hdir (j : SubquarterIndex S X) :
      Measure.dirac (indexEnergy S X j) (Iic t) = if indexEnergy S X j ∈ Iic t then 1 else 0 := by
    rw [Measure.dirac_apply' _ measurableSet_Iic]
    rfl
  unfold sourceEnergyMeasure
  rw [Measure.sum_apply _ measurableSet_Iic]
  simp_rw [hdir]
  rw [tsum_eq_sum (s := hK.toFinset)]
  · rw [Finset.sum_congr rfl (g := fun _ => (1:ℝ≥0∞)) (fun j hj => by
      have hh : indexEnergy S X j ∈ Iic t := hK.mem_toFinset.mp hj
      exact ite_eq_left hh), Finset.sum_const, nsmul_eq_mul, mul_one]
    have hmem (j : SubquarterIndex S X) : j ∈ K ↔ j.val ∈ Q := by
      constructor
      · intro hj
        exact ⟨_,indexEnergy_spec S X j,hj⟩
      · rintro ⟨ell,hj,h⟩
        have he : ell = (indexEnergy S X j).val :=
          Option.some.inj (hj.symm.trans (indexEnergy_spec S X j))
        change (indexEnergy S X j).val ≤ t.val
        simpa only [← he] using h
    have hcard : hK.toFinset.card = hQ.toFinset.card := by
      apply Finset.card_bij (fun j _ => j.val)
      · intro j hj
        exact hQ.mem_toFinset.mpr ((hmem j).mp (hK.mem_toFinset.mp hj))
      · intro j _ k _ hh
        exact Subtype.ext hh
      · intro j hj
        obtain ⟨ell,hj',hle⟩ := hQ.mem_toFinset.mp hj
        let jj : SubquarterIndex S X := ⟨j,ell,hj',hle.trans_lt t.property.2⟩
        exact ⟨jj,hK.mem_toFinset.mpr ((hmem jj).mpr (hQ.mem_toFinset.mp hj)),rfl⟩
    rw [hcard]
    simp only [huangPositiveCount, Nat.card_coe_set_eq]
    exact_mod_cast (Set.ncard_eq_toFinset_card Q hQ).symm
  · intro j hj
    exact ite_eq_right (fun hx => hj (hK.mem_toFinset.mpr hx))

private theorem actual_prefix_eq_count (S : SpectralGeometry H) (R : HuangSpectralRealization G H A S)
    {g n : ℕ} (hs : Stable g n) (X : G.Moduli g n (fun _ => 0)) (t : ActualOperator.LowEnergy) :
    actualPositiveEnergyPrefixCount W hGraph X t = (huangPositiveCount S X t.val : ℝ) := by
  rw [actualPositiveEnergyPrefixCount, dite_eq_left hs,
    actual_lowEnergyMeasure_eq_source S A R B W hGraph g n hs X, source_prefix_eq_count S R,
    ENNReal.toReal_natCast]

/-- The original actual full-multiplicity count is finite in every compact
closed energy prefix. -/
theorem actual_positive_energy_prefix_finite (S : SpectralGeometry H)
    (R : HuangSpectralRealization G H A S) {g n : ℕ} (hs : Stable g n)
    (X : G.Moduli g n (fun _ => 0)) (t : ActualOperator.LowEnergy) :
    ActualOperator.lowEnergyMeasure (Wrappers.sourceLift W g n hs X).group
      (hGraph g n hs X) (Iic t) ≠ ⊤ := by
  rw [actual_lowEnergyMeasure_eq_source S A R B W hGraph g n hs X, source_prefix_eq_count S R]
  exact ENNReal.natCast_ne_top _

private theorem actual_prefix_ramp_bounds (S : SpectralGeometry H)
    (R : HuangSpectralRealization G H A S) {g n : ℕ} (hs : Stable g n)
    (X : G.Moduli g n (fun _ => 0)) (a b : ActualOperator.LowEnergy) (hab : a < b) :
    actualPositiveEnergyPrefixCount W hGraph X a ≤
      actualPositiveEnergyTest W hGraph g n X (prefixRamp a b hab) ∧
    actualPositiveEnergyTest W hGraph g n X (prefixRamp a b hab) ≤
      actualPositiveEnergyPrefixCount W hGraph X b := by
  have hfinite : ActualOperator.lowEnergyMeasure (Wrappers.sourceLift W g n hs X).group
      (hGraph g n hs X) (Iic b) ≠ ⊤ := by
    rw [actual_lowEnergyMeasure_eq_source S A R B W hGraph g n hs X, source_prefix_eq_count S R]
    exact ENNReal.natCast_ne_top _
  simpa only [actualPositiveEnergyPrefixCount, actualPositiveEnergyTest, dite_eq_left hs] using
    prefixRamp_integral_bounds a b hab _ hfinite

omit hGraph in
private theorem prefix_ramp_approximation (F : ActualFunnelFamily) (t : ActualOperator.LowEnergy)
    (ht : 0 < t.val) (ε : ℝ) (hε : 0 < ε) :
    ∃ a b : ActualOperator.LowEnergy, a < t ∧ t < b ∧
      |(fixedEnergyLimitMeasure F (Iic a)).toReal - (fixedEnergyLimitMeasure F (Iic t)).toReal| < ε ∧
      |(fixedEnergyLimitMeasure F (Iic b)).toReal - (fixedEnergyLimitMeasure F (Iic t)).toReal| < ε := by
  have hc := (fixed_energy_prefix_mass_continuous F).continuousAt (x := t)
  obtain ⟨ρ,hρ,hr⟩ := Metric.continuousAt_iff.mp hc ε hε
  let d : ℝ := min (ρ/2) (min (t.val/2) ((1/4 - t.val)/2))
  have hd : 0 < d := lt_min (by positivity) (lt_min (by positivity) (by linarith [t.property.2]))
  have hdρ : d < ρ := (min_le_left _ _).trans_lt (by linarith)
  have hdt : d ≤ t.val/2 := (min_le_right _ _).trans (min_le_left _ _)
  have hdq : d ≤ (1/4 - t.val)/2 := (min_le_right _ _).trans (min_le_right _ _)
  let a : ActualOperator.LowEnergy := ⟨t.val-d,by linarith,by linarith [t.property.2]⟩
  let b : ActualOperator.LowEnergy := ⟨t.val+d,by linarith,by linarith [t.property.2]⟩
  have hAt : a < t := by change t.val-d < t.val; linarith
  have htB : t < b := by change t.val < t.val+d; linarith
  refine ⟨a,b,hAt,htB,?_,?_⟩
  · have hda : dist a t < ρ := by
      change dist (t.val-d) t.val < ρ
      rw [Real.dist_eq, show t.val-d-t.val = -d by ring, abs_neg, abs_of_pos hd]
      exact hdρ
    simpa only [Real.dist_eq] using hr hda
  · have hdb : dist b t < ρ := by
      change dist (t.val+d) t.val < ρ
      rw [Real.dist_eq, show t.val+d-t.val = d by ring, abs_of_pos hd]
      exact hdρ
    simpa only [Real.dist_eq] using hr hdb

/-- Expected counts of the whole actual positive spectrum on a closed
subquarter window converge after the original n²/g normalization. -/
theorem actual_sublinear_expected_closed_prefix
    (D : ClassicalBorderedWPSource W A.bordered)
    (S : SpectralGeometry H) (R : HuangSpectralRealization G H A S)
    (F : SchulzeExact.NormalSourceFamily) (BG : ∀ s : Waist, CoreGeodesicBackground s)
    (J : PlanarJordanClassics) (PC : PlanarRegionClassics) (b : HuangBump)
    (g n : ℕ → ℕ) (hg : Tendsto g atTop atTop) (hn : Tendsto n atTop atTop)
    (hSub : Tendsto (fun i => (n i : ℝ) / (g i : ℝ)) atTop (𝓝 0))
    (t : ActualOperator.LowEnergy) (ht : 0 < t.val) :
    (∀ᶠ i in atTop, Integrable
      (fun X : G.Moduli (g i) (n i) (fun _ => 0) =>
        actualPositiveEnergyPrefixCount W hGraph X t / ((n i : ℝ)^2 / g i))
      (wpProbability G (g i) (n i))) ∧
    Tendsto (fun i => ∫ X : G.Moduli (g i) (n i) (fun _ => 0),
      actualPositiveEnergyPrefixCount W hGraph X t / ((n i : ℝ)^2 / g i)
      ∂wpProbability G (g i) (n i))
      atTop (𝓝 ((fixedEnergyLimitMeasure (SchulzeExact.positiveFamily F) (Iic t)).toReal)) := by
  let μ := fixedEnergyLimitMeasure (SchulzeExact.positiveFamily F)
  let scale : ℕ → ℝ := fun i => (n i : ℝ)^2 / g i
  let Z := fun (i : ℕ) (X : G.Moduli (g i) (n i) (fun _ => 0)) =>
    actualPositiveEnergyPrefixCount W hGraph X t / scale i
  have hStable : ∀ᶠ i in atTop, Stable (g i) (n i) := by
    filter_upwards [hg.eventually (eventually_ge_atTop 2)] with i hi
    unfold Stable
    omega
  have hI : ∀ᶠ i in atTop, Integrable (Z i) (wpProbability G (g i) (n i)) := by
    obtain ⟨_,c,_,htc,_,_⟩ := prefix_ramp_approximation (SchulzeExact.positiveFamily F)
      t ht 1 zero_lt_one
    let fhi := prefixRamp t c htc
    have h := actual_fixed_energy_expected_spectrum_of_sublinear_cusps G H A B W D S R hGraph F BG J PC b
      g n hg hn hSub fhi
    filter_upwards [h.1,hStable] with i hi hs
    have hMeas := ((measurable_of_countable (fun k : ℕ => (k:ℝ))).comp
      (DetectorProof.measurable_positiveCount S (g i) (n i) t.val)).div_const (scale i)
    apply hi.mono' (by
      simpa only [Z,actual_prefix_eq_count W hGraph S R hs,Function.comp_apply] using hMeas.aestronglyMeasurable)
    apply ae_of_all
    intro X
    have hNonneg : 0 ≤ Z i X := by
      simp only [Z,actual_prefix_eq_count W hGraph S R hs]
      dsimp [scale]
      positivity
    rw [Real.norm_eq_abs,abs_of_nonneg hNonneg]
    exact div_le_div_of_nonneg_right (actual_prefix_ramp_bounds W hGraph S R hs X t c htc).1 (by
      dsimp [scale]
      positivity)
  refine ⟨hI, ?_⟩
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨a,c,hat,htc,ha,hc⟩ := prefix_ramp_approximation (SchulzeExact.positiveFamily F)
    t ht (ε/3) (by positivity)
  let flo := prefixRamp a t hat
  let fhi := prefixRamp t c htc
  have hlo := actual_fixed_energy_expected_spectrum_of_sublinear_cusps G H A B W D S R hGraph F BG J PC b
    g n hg hn hSub flo
  have hhi := actual_fixed_energy_expected_spectrum_of_sublinear_cusps G H A B W D S R hGraph F BG J PC b
    g n hg hn hSub fhi
  let : IsFiniteMeasureOnCompacts μ := (fixedEnergyLimitMeasure_regular (SchulzeExact.positiveFamily F)).1
  have hloModel : (μ (Iic a)).toReal ≤ ∫ x, flo x ∂μ :=
    (prefixRamp_integral_bounds a t hat μ ((physical_lowEnergy_prefix_isCompact t).measure_lt_top.ne)).1
  have hhiModel : (∫ x, fhi x ∂μ) ≤ (μ (Iic c)).toReal :=
    (prefixRamp_integral_bounds t c htc μ ((physical_lowEnergy_prefix_isCompact c).measure_lt_top.ne)).2
  have hlow := (Metric.tendsto_nhds.mp hlo.2) (ε/3) (by positivity)
  have hhigh := (Metric.tendsto_nhds.mp hhi.2) (ε/3) (by positivity)
  filter_upwards [hI,hStable,hlo.1,hhi.1,hlow,hhigh] with i hi hs hiLo hiHi hLo hHi
  have hL : (∫ X, actualPositiveEnergyTest W hGraph (g i) (n i) X flo / scale i
      ∂wpProbability G (g i) (n i)) ≤ ∫ X, Z i X ∂wpProbability G (g i) (n i) :=
    integral_mono hiLo hi fun X => div_le_div_of_nonneg_right
      (actual_prefix_ramp_bounds W hGraph S R hs X a t hat).2 (by dsimp only [scale]; positivity)
  have hU : (∫ X, Z i X ∂wpProbability G (g i) (n i)) ≤
      ∫ X, actualPositiveEnergyTest W hGraph (g i) (n i) X fhi / scale i
      ∂wpProbability G (g i) (n i) :=
    integral_mono hi hiHi fun X => div_le_div_of_nonneg_right
      (actual_prefix_ramp_bounds W hGraph S R hs X t c htc).1 (by dsimp only [scale]; positivity)
  rw [Real.dist_eq] at hLo hHi ⊢
  apply abs_lt.mpr
  change -ε < (∫ X, Z i X ∂wpProbability G (g i) (n i)) - (μ (Iic t)).toReal ∧
    (∫ X, Z i X ∂wpProbability G (g i) (n i)) - (μ (Iic t)).toReal < ε
  have ha' := (abs_lt.mp ha).1
  have hc' := (abs_lt.mp hc).2
  have hLo' := (abs_lt.mp hLo).1
  have hHi' := (abs_lt.mp hHi).2
  dsimp only [μ,scale] at *
  constructor <;> linarith only [ha',hc',hLo',hHi',hL,hU,hloModel,hhiModel,hε]

/-- Exact mass of the model prefix [0,1/4−t] in the flat waist coordinate. -/
theorem fixed_energy_deficit_prefix_mass (F : ActualFunnelFamily) (t : ℝ)
    (ht : 0 < t) (htq : t < 1/4) :
    let e : ActualOperator.LowEnergy := ⟨1/4-t,sub_nonneg.mpr htq.le,sub_lt_self _ ht⟩
    (fixedEnergyLimitMeasure F (Iic e)).toReal = edgeIntensityConstant * edgeProfileTailLength t := by
  dsimp only
  let e : ActualOperator.LowEnergy := ⟨1/4-t,sub_nonneg.mpr htq.le,sub_lt_self _ ht⟩
  have he0 : 0 < e.val := sub_pos.mpr htq
  have hs : 0 < energyHomeomorph.symm e := by
    have hz : energyHomeomorph 0 < e := by
      change (energyHomeomorph 0).val < e.val
      rw [energyHomeomorph_zero]
      exact he0
    have hh := energyOrderIso.symm.strictMono hz
    simpa [energyHomeomorph] using hh
  let s : Waist := ⟨(energyHomeomorph.symm e : ℝ), NNReal.coe_pos.mpr hs⟩
  have heq : fixedEnergyToSpectrum F s = e := by
    rw [fixedEnergyToSpectrum_eq]
    exact energyHomeomorph.apply_symm_apply e
  have hy : edgeProfile (waistCoordinate s.val) = t := by
    have he := congrArg Subtype.val ((deficitProfileEnergy_coordinate F s).trans heq)
    rw [deficitProfileEnergy_val] at he
    change 1/4-edgeProfile (waistCoordinate s.val) = 1/4-t at he
    linarith
  have hnonneg : 0 ≤ waistCoordinate s.val := by
    unfold waistCoordinate
    linarith [one_le_cosh (s.val/2)]
  obtain ⟨hLength,hlevel,_,_⟩ :=
    WP.V5.Spectral.HeckeTailMomentProof.actual_edge_tail_exact t ht htq
  have hu : waistCoordinate s.val = edgeProfileTailLength t :=
    WP.V5.Spectral.HeckeProfileProof.edgeProfile_strictAntiOn.injOn hnonneg hLength.le (hy.trans hlevel.symm)
  change (fixedEnergyLimitMeasure F (Iic e)).toReal = _
  rw [fixed_energy_prefix_mass_eq]
  exact congrArg (fun y => edgeIntensityConstant*y) hu

/-- Expected-count clause of (16.7). The rescaling is literal n²/g and
the actual closed energy window is [0,1/4−t]; the measure already excludes
the constant eigenmode. -/
theorem actual_rare_deficit_expected_count
    (D : ClassicalBorderedWPSource W A.bordered)
    (S : SpectralGeometry H) (R : HuangSpectralRealization G H A S)
    (F : SchulzeExact.NormalSourceFamily) (BG : ∀ s : Waist, CoreGeodesicBackground s)
    (J : PlanarJordanClassics) (PC : PlanarRegionClassics) (b : HuangBump)
    (g n : ℕ → ℕ) (hg : Tendsto g atTop atTop) (hn : Tendsto n atTop atTop)
    (hRare : Tendsto (fun i => (n i : ℝ) / sqrt (g i : ℝ)) atTop (𝓝 0))
    (t : ℝ) (ht : 0 < t) (htq : t < 1/4) :
    let e : ActualOperator.LowEnergy := ⟨1/4-t,sub_nonneg.mpr htq.le,sub_lt_self _ ht⟩
    Tendsto (fun i => (∫ X : G.Moduli (g i) (n i) (fun _ => 0),
      actualPositiveEnergyPrefixCount W hGraph X e ∂wpProbability G (g i) (n i)) /
      ((n i : ℝ)^2 / g i)) atTop (𝓝 (edgeIntensityConstant * edgeProfileTailLength t)) := by
  let e : ActualOperator.LowEnergy := ⟨1/4-t,sub_nonneg.mpr htq.le,sub_lt_self _ ht⟩
  have he : 0 < e.val := sub_pos.mpr htq
  have h := (actual_sublinear_expected_closed_prefix W hGraph D S R F BG J PC b g n hg hn
    (rare_cusp_density g n hg hRare) e he).2
  rw [show (fixedEnergyLimitMeasure (SchulzeExact.positiveFamily F) (Iic e)).toReal =
    edgeIntensityConstant * edgeProfileTailLength t from
      fixed_energy_deficit_prefix_mass (SchulzeExact.positiveFamily F) t ht htq] at h
  simpa only [integral_div, e] using h

end WP.V5.Stage1.FixedEnergy
