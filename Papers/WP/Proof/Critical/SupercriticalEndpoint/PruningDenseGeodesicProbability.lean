import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningDenseCheegerUpper
import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningDenseGeodesicRatio
import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningDenseSpectrumP1
import Papers.WP.Proof.Probability.PoissonVoidProbability

/-! The original WP convergence of the spectral gap-to-geodesic ratio.
The final comparison transfers to the actual BV Cheeger constant once the
lower inequality is available on the same source surface. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z

namespace WP.V5.Stage1.PruningCapScoreComparison

open Set Filter MeasureTheory WP.External WP.Probability WP.RandomGeometry
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.CoreSL WP.V5.Local.WPSource
open WP.V5.Stage1.CoherentLift WP.V5.PreassignedCut WP.Geometry.HyperbolicModel
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge WP.Geometry.HyperbolicModel.FiniteCut
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Wrappers
open WP.V5.DenseGeometry WP.V5.DenseCapCount WP.V5.DenseShifts WP.V5.EndpointWaists
open WP.V5.DenseScales
open WP.V5.Stage1.PruningScoreLawTransfer WP.V5.Stage1.ActualPointProcessMatching
open WP.Spectral.RelativeGeodesic
open scoped UpperHalfPlane MatrixGroups NNReal ENNReal _root_.Topology

private theorem original_cap_void_probability_tendsto
    {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
    (H : HyperbolicCurveGeometry.{u, v, w} G) (n : ℕ → ℕ) (hn : DenseGrowth n)
    (Q : ProbabilityMeasure (PointMeasure ℝ≥0))
    (hQ : IsPoissonPointProcessLaw ℝ≥0 quadraticLengthIntensity Q)
    (hcap : LawConverges (fun g => wpProbability G g (n g))
      (fun _ X => originalCapScorePoint H X univ) Q id) (t : ℝ≥0) :
    Tendsto (fun g => (wpProbability G g (n g)).real
      {X | capScoreCount H X (t : ℝ) univ = 0}) atTop (𝓝 (Real.exp (-((t : ℝ)^2)))) := by
  let μ := fun g => wpProbability G g (n g)
  let B : Fin 1 → RelCompactBorelWindow ℝ≥0 := fun _ => nnrealPrefixWindow t
  let Y := fun g (X : G.Moduli g (n g) (fun _ => 0)) => originalCapScorePoint H X univ
  let rates := windowRates ℝ≥0 quadraticLengthIntensity B
  let Z := fun g X => windowCountVector ℝ≥0 B (Y g X)
  have hn₂ := (dense_cusps_tendsto n hn).eventually_ge_atTop 2
  have hpos := eventually_ge_atTop (1 : ℕ)
  have hprob := WP.Spectral.wpProbability_eventually_probability P G n
    ((dense_cusps_tendsto n hn).eventually_ge_atTop 1)
  have hY : ∀ᶠ g in atTop, AEMeasurable (Y g) (μ g) := by
    filter_upwards [hpos, hn₂] with g hg hng
    exact originalCapScorePoint_aemeasurable H hg hng univ _
  have hprefix := prefix_vector_law_of_point_law μ Y hprob hY Q
    (fun s => poisson_pointMeasure_no_atom_at quadraticLengthIntensity Q hQ s (measure_singleton s))
    hcap (fun _ : Fin 1 => t)
  have htarget := hQ 1 B (fun i j hne => (hne (Subsingleton.elim i j)).elim)
  have hcounts : LawConverges μ Z (productPoissonMeasure rates) id := by
    intro f
    have hh := hprefix f
    change Tendsto (fun g => ∫ x, f (Z g x) ∂μ g) atTop
      (𝓝 (∫ x, f (windowCountVector ℝ≥0 B x) ∂(Q : Measure _))) at hh
    have he := integral_map htarget.aemeasurable f.continuous.aestronglyMeasurable
    rw [htarget.map_eq] at he
    rw [← he] at hh
    exact hh
  have hmeas : ∀ᶠ g in atTop, Measurable (Z g) := by
    filter_upwards [hpos, hn₂] with g hg hng
    have he : Z g = fun X (_ : Fin 1) => capScoreCount H X (t : ℝ) univ := by
      funext X i
      exact originalCapScorePoint_prefix_count H hg hng X univ t
    rw [he]
    exact Measurable.of_eval (fun _ => capScoreCount_measurable H g (n g) t univ)
  have hv := poisson_void_probability_tendsto μ Z rates hmeas hcounts (0 : Fin 1)
  have hr : (rates (0 : Fin 1) : ℝ) = (t : ℝ)^2 := by
    change ((quadraticLengthIntensity (Iic t)).toNNReal : ℝ) = _
    rw [quadraticLengthIntensity_Iic]
    exact ENNReal.toReal_ofReal (sq_nonneg _)
  rw [hr] at hv
  apply hv.congr'
  filter_upwards [hpos, hn₂] with g hg hng
  change (μ g).real {X | (Y g X).count ℝ≥0 (nnrealPrefixWindow t) = 0} = _
  simp only [Y, μ, originalCapScorePoint_prefix_count H hg hng]

/-- Under (18.6), the upper probability bound for an empty positive
spectral prefix follows from the harmonic trial inequality and the
original cap-score Poisson law. -/
theorem source_dense_spectrum_void_probability_upper
    {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
    {H : HyperbolicCurveGeometry.{u, v, w} G}
    (A : AmbientRealization H) (T : MulticurveTopology.{u, v, w, z} G H)
    (AC : AmbientCurveCompatibility A T) (Cuts : ActualCutRealizationData A T AC.complete_domain)
    (B : SourceBundle A AC.complete_domain) (W : ClassicalWPSource B)
    (hGraph : SourceGraphCertificates W) (R : SpectralClassicalRegularity W hGraph)
    (C : CollarGeometry G H T) (MI : MirzakhaniIntegration G H T)
    (RG : MulticurveRestrictionGeometry G H T)
    (n : ℕ → ℕ) (hn : DenseGrowth n) (hw : PersistenceWindow P n)
    (t : ℝ≥0) (η : ℝ) (hη : 0 < η) :
    ∀ᶠ g in atTop, (wpProbability G g (n g)).real
      {X | (sourceDenseSpectrumPoint W hGraph R g (n g) X).count ℝ≥0 (nnrealPrefixWindow t) = 0} ≤
        Real.exp (-((t : ℝ)^2)) + η := by
  let f (z : ℝ) := Real.exp (-(((1 - z) * (t : ℝ))^2))
  have hf : Continuous f := by unfold f; fun_prop
  have hlim : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 (Real.exp (-((t : ℝ)^2)))) := by
    have h : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 (f 0)) := hf.continuousAt.continuousWithinAt
    simpa only [f, sub_zero, one_mul] using h
  have hzpos : ∀ᶠ z in 𝓝[>] (0 : ℝ), 0 < z := self_mem_nhdsWithin
  have hzless : ∀ᶠ z in 𝓝[>] (0 : ℝ), z < 1 :=
    nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 from zero_lt_one))
  obtain ⟨z, hzpos, hzless, hzsmall⟩ := (hzpos.and (hzless.and (hlim.eventually_lt_const
    (show Real.exp (-((t : ℝ)^2)) < Real.exp (-((t : ℝ)^2)) + η / 3 by linarith)))).exists
  let ζ : ℝ≥0 := ⟨z, hzpos.le⟩
  have hζ₀ : 0 < ζ := NNReal.coe_pos.mp hzpos
  have hζ₁ : ζ < 1 := by exact_mod_cast hzless
  let s : ℝ≥0 := (1 - ζ) * t
  have hs : (s : ℝ) = (1 - z) * (t : ℝ) := by
    rw [show (s : ℝ) = (1 - (ζ : ℝ)) * (t : ℝ) by
      simp only [s, NNReal.coe_mul, NNReal.coe_sub hζ₁.le, NNReal.coe_one]]
    rfl
  let Q := poissonPointProcessLaw quadraticLengthIntensity
  have hQ := poissonPointProcessLaw_isPoisson quadraticLengthIntensity
  have hsub := WP.V5.Stage1.PruningRetainedStarComparison.persistence_subcubic P n hn hw
  have hCap := original_cap_score_poisson H T C MI n hn hsub Q hQ
  have hVoid := (original_cap_void_probability_tendsto H n hn Q hQ hCap s).eventually_lt_const
    (show Real.exp (-((s : ℝ)^2)) < Real.exp (-((t : ℝ)^2)) + η / 3 by rw [hs]; exact hzsmall)
  let c : ℝ := 1 / (4 * Real.pi)
  have hc : 0 < c := by dsimp [c]; positivity
  have hcδ : 2 * Real.pi * c < 1 := by
    change 2 * Real.pi * (1 / (4 * Real.pi)) < 1
    rw [mul_one_div, div_lt_iff₀ (mul_pos (by norm_num) Real.pi_pos)]
    linarith [Real.pi_pos]
  obtain ⟨Bad, _, hBad, hCounts⟩ := source_dense_spectrum_prefix_ge_cap_scores_without_m1
    A T AC Cuts B W hGraph R C MI RG n hn hw 1 8 c one_pos le_rfl hc hcδ t ζ hζ₀ hζ₁
  filter_upwards [hVoid, hBad.eventually_lt_const (show 0 < η / 3 by positivity), hCounts,
    eventually_ge_atTop (1 : ℕ), (dense_cusps_tendsto n hn).eventually_ge_atTop 2] with
    g hVoidG hBadG hCountG hg hng
  let μ := wpProbability G g (n g)
  let V : Set (G.Moduli g (n g) (fun _ => 0)) := {X | capScoreCount H X (s : ℝ) univ = 0}
  let D := {X | (sourceDenseSpectrumPoint W hGraph R g (n g) X).count ℝ≥0 (nnrealPrefixWindow t) = 0}
  let _ := wpProbability_isFinite G g (n g)
  have hSubset : D ⊆ Bad g ∪ V := by
    intro X hX
    by_cases h : X ∈ Bad g
    · exact Or.inl h
    · apply Or.inr
      have hle := hCountG X h t le_rfl
      dsimp only at hle
      change (sourceDenseSpectrumPoint W hGraph R g (n g) X).count ℝ≥0 (nnrealPrefixWindow t) = 0 at hX
      change capScoreCount H X (s : ℝ) univ = 0
      rw [originalCapScorePoint_prefix_count H hg hng] at hle
      exact Nat.eq_zero_of_le_zero (hle.trans_eq hX)
  calc
    μ.real D ≤ (μ (Bad g) + μ V).toReal :=
      ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩)
        ((measure_mono hSubset).trans (measure_union_le _ _))
    _ = μ.real (Bad g) + μ.real V :=
      ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)
    _ ≤ Real.exp (-((t : ℝ)^2)) + η := by
      change μ.real V < Real.exp (-((t : ℝ)^2)) + η / 3 at hVoidG
      change μ.real (Bad g) < η / 3 at hBadG
      linarith

/-- The upper gap survival bound on the paper's original `A_g` scale.
The PS prefix readout uses the same original gap and the deterministic
normalization ratio converges to one. -/
theorem source_dense_gap_Ag_survival_probability_upper
    {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
    {H : HyperbolicCurveGeometry.{u, v, w} G}
    (A : AmbientRealization H) (T : MulticurveTopology.{u, v, w, z} G H)
    (AC : AmbientCurveCompatibility A T) (Cuts : ActualCutRealizationData A T AC.complete_domain)
    (B : SourceBundle A AC.complete_domain) (W : ClassicalWPSource B)
    (hGraph : SourceGraphCertificates W) (R : SpectralClassicalRegularity W hGraph)
    (C : CollarGeometry G H T) (MI : MirzakhaniIntegration G H T)
    (RG : MulticurveRestrictionGeometry G H T)
    (n : ℕ → ℕ) (hn : DenseGrowth n) (hw : PersistenceWindow P n)
    (t : ℝ) (ht : 0 ≤ t) (η : ℝ) (hη : 0 < η) :
    ∀ᶠ g in atTop, (wpProbability G g (n g)).real
      {X | t < supercriticalScale P g (n g) * sourceActualGap W hGraph g (n g) X} ≤
        Real.exp (-t ^ 2) + η := by
  let f (r : ℝ) := Real.exp (-(t / r) ^ 2)
  have hf : ContinuousAt f 1 := by
    unfold f
    exact Real.continuous_exp.continuousAt.comp
      (((continuousAt_const.div continuousAt_id one_ne_zero).pow 2).neg)
  have hlim : Tendsto f (𝓝[>] (1 : ℝ)) (𝓝 (Real.exp (-t^2))) := by
    have h : Tendsto f (𝓝[>] (1 : ℝ)) (𝓝 (f 1)) := hf.continuousWithinAt
    simpa only [f, div_one] using h
  have hrpos : ∀ᶠ r in 𝓝[>] (1 : ℝ), 1 < r := self_mem_nhdsWithin
  obtain ⟨r, hr, hrsmall⟩ := (hrpos.and (hlim.eventually_lt_const
    (show Real.exp (-t^2) < Real.exp (-t^2) + η / 2 by linarith))).exists
  have hr₀ : 0 < r := zero_lt_one.trans hr
  let s : ℝ≥0 := ⟨t / r, div_nonneg ht hr₀.le⟩
  have hη' : 0 < η / 2 := by positivity
  have hVoid := source_dense_spectrum_void_probability_upper A T AC Cuts B W hGraph R C MI RG
    n hn hw s (η / 2) hη'
  have hP : 0 < physicalP := by unfold physicalP; positivity
  have hn₂ := (dense_cusps_tendsto n hn).eventually_ge_atTop 2
  have hRatio := (actual_scale_quotient_tendsto P n hn₂).eventually_lt_const
    (show physicalP < r * physicalP by simpa using mul_lt_mul_of_pos_right hr hP)
  have hQuarter := WP.V5.Stage1.PruningRetainedStarComparison.persistence_window_subquarter P n hn hw
    ((s : ℝ) / physicalP) (div_nonneg s.property hP.le)
  filter_upwards [hVoid, hRatio, hQuarter, eventually_ge_atTop (1 : ℕ), hn₂] with
    g hV hR h₄ hg hng
  let μ := wpProbability G g (n g)
  let _ := wpProbability_isFinite G g (n g)
  have hS := (dense_parameters_positive P g (n g) hg hng).2.2.2.2
  have hA : 0 < supercriticalScale P g (n g) := by
    unfold supercriticalScale
    exact mul_pos hP (Real.sqrt_pos.mpr
      (mul_pos (pantsScale_positive g (n g) hg hng)
        (dense_parameters_positive P g (n g) hg hng).2.2.2.1))
  have h₄' : (s : ℝ) / (physicalP * denseS P g (n g)) < 1 / 4 := by
    rwa [← div_div]
  have hSubset : {X | t < supercriticalScale P g (n g) * sourceActualGap W hGraph g (n g) X} ⊆
      {X | (sourceDenseSpectrumPoint W hGraph R g (n g) X).count ℝ≥0 (nnrealPrefixWindow s) = 0} := by
    intro X hX
    apply (source_gap_PS_gt_iff_prefix_void A W hGraph R hg hng X s h₄').mp
    let gap := sourceActualGap W hGraph g (n g) X
    change t < supercriticalScale P g (n g) * gap at hX
    have hgap : 0 < gap := (mul_pos_iff_of_pos_left hA).mp (ht.trans_lt hX)
    have hscale : supercriticalScale P g (n g) ≤ r * (physicalP * denseS P g (n g)) := by
      rw [← mul_assoc]
      exact ((div_lt_iff₀ hS).mp hR).le
    change t / r < (physicalP * denseS P g (n g)) * gap
    apply (div_lt_iff₀ hr₀).mpr
    calc
      t < supercriticalScale P g (n g) * gap := hX
      _ ≤ (r * (physicalP * denseS P g (n g))) * gap :=
        mul_le_mul_of_nonneg_right hscale hgap.le
      _ = (physicalP * denseS P g (n g)) * gap * r := by ring
  have hm := ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono (μ := μ) hSubset)
  have hs : Real.exp (-((s : ℝ)^2)) < Real.exp (-t^2) + η / 2 := hrsmall
  calc
    _ ≤ _ := hm.trans hV
    _ ≤ _ := by linarith

/-- The same relative first-point enclosure applies to both physical spectral scalings. -/
theorem reciprocal_window_tolerance (δ : ℝ) (hδ : 0 < δ) :
    ∃ ζ : ℝ≥0, 0 < ζ ∧ ζ < 1 ∧ ∀ q : ℝ,
      1 / (Real.pi * (1 + (ζ : ℝ))) ≤ q → q ≤ 1 / (Real.pi * (1 - (ζ : ℝ))) →
      |q - 1 / Real.pi| ≤ δ := by
  let z := min (1/2 : ℝ) (Real.pi*δ/4)
  have hz : 0 < z := lt_min (by norm_num) (by positivity)
  have hz₁ : z ≤ 1/2 := min_le_left _ _
  have hzδ : z ≤ Real.pi * δ / 4 := min_le_right _ _
  refine ⟨⟨z,hz.le⟩, hz, (show z < 1 by linarith), ?_⟩
  intro q hlo hhi
  change 1/(Real.pi*(1+z)) ≤ q at hlo
  change q ≤ 1/(Real.pi*(1-z)) at hhi
  have ht₁ : 0 < Real.pi*(1+z) := mul_pos Real.pi_pos (by linarith)
  have ht₂ : 0 < Real.pi*(1-z) := mul_pos Real.pi_pos (by linarith)
  have hA : 1/Real.pi - δ ≤ 1/(Real.pi*(1+z)) := by
    apply (le_div_iff₀ ht₁).mpr
    have h := mul_le_mul_of_nonneg_left (show (1:ℝ) ≤ 1+z by linarith)
      (mul_pos Real.pi_pos hδ).le
    have he : (1/Real.pi - δ)*(Real.pi*(1+z)) = 1+z - (Real.pi*δ)*(1+z) := by
      field_simp [Real.pi_ne_zero]
    rw [he]
    linarith only [h, hzδ, mul_pos Real.pi_pos hδ]
  have hB : 1/(Real.pi*(1-z)) ≤ 1/Real.pi + δ := by
    apply (div_le_iff₀ ht₂).mpr
    have h := mul_le_mul_of_nonneg_left (show (1/2:ℝ) ≤ 1-z by linarith)
      (mul_pos Real.pi_pos hδ).le
    have he : (1/Real.pi + δ)*(Real.pi*(1-z)) = 1-z + (Real.pi*δ)*(1-z) := by
      field_simp [Real.pi_ne_zero]
    rw [he]
    linarith only [h, hzδ, mul_pos Real.pi_pos hδ]
  exact abs_le.mpr ⟨by linarith [hA.trans hlo], by linarith [hhi.trans hB]⟩

/-- The actual relaxed-perimeter Cheeger constant on the very SL lift used
by `sourceActualGap`. At stable types this is the observable of
`sourceCheegerENN`; the irrelevant unstable prefix has value zero. -/
def sourceActualBVCheeger
    {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
    {H : HyperbolicCurveGeometry.{u, v, w} G} {A : AmbientRealization H}
    {hc : CompleteAmbient A} {B : SourceBundle A hc} (W : ClassicalWPSource B)
    (g n : ℕ) (X : G.Moduli g n (fun _ => 0)) : ℝ≥0∞ :=
  if hs : WP.Stable g n then
    Cheeger.actualBVCheeger (sourceLift W g n hs X).group else 0

section Actual

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G}
  (A : AmbientRealization H) (T : MulticurveTopology.{u, v, w, z} G H)
  (AC : AmbientCurveCompatibility A T) (Cuts : ActualCutRealizationData A T AC.complete_domain)
  (B : SourceBundle A AC.complete_domain) (W : ClassicalWPSource B)
  (hGraph : SourceGraphCertificates W) (R : SpectralClassicalRegularity W hGraph)
  (C : CollarGeometry G H T) (MI : MirzakhaniIntegration G H T)
  (RG : MulticurveRestrictionGeometry G H T)
  (hm1 : ∀ {g n r : ℕ} {X : G.Moduli g n (fun _ => 0)}
    (o : T.Orbit g n r) (f : Fin r → H.Primitive g n X) (ho : T.orbitMem o X f)
    (l : SL2Lift (sourceDeck (A.model g n X).surface)),
    let B := A.model g n X
    let hcomplete := AC.complete_domain g n X
    letI : DiscreteTopology l.group := source_lift_discrete B.surface l
    letI : IsCancelSMul l.group ℍ := source_lift_free B.surface l
    let F₀ := physicalCut A X f
    let F := cutClasses B.surface hcomplete B.curves l F₀
    let hs := WP.V5.Stage1.PrimitiveTransport.mappedFiniteCut_simple B.surface hcomplete
      B.curves l F₀ (physicalCut_simple A T AC o X f ho)
    let hd := WP.V5.Stage1.PrimitiveTransport.mappedFiniteCut_disjoint B.surface hcomplete
      B.curves l F₀ (physicalCut_disjoint A T AC o X f ho)
    ∀ (x : ℍ) (hx : x ∈ cutOpen l.group F),
      FiniteCutLemmaM1 l.group (source_lift_finite_area B.surface hcomplete l) F hs hd x hx)
  (n : ℕ → ℕ) (hn : DenseGrowth n) (hw : PersistenceWindow P n)
  (C₀ C₁ c : ℝ) (hC₀ : 0 < C₀) (hC₁ : 8 ≤ C₁) (hc : 0 < c)
  (hcδ : 2 * Real.pi * c < 1)
  (Q : ProbabilityMeasure (PointMeasure ℝ≥0))
  (hQ : IsPoissonPointProcessLaw ℝ≥0 quadraticLengthIntensity Q)
  (hcap : LawConverges (fun g => wpProbability G g (n g))
    (fun _ X => originalCapScorePoint H X univ) Q id)

include T AC Cuts R C MI RG hm1 hn hw hC₀ hC₁ hc hcδ hQ hcap

/-- Common good windows expose the actual first all-mark cap score and its
exact equality to the scaled geodesic Cheeger infimum. The cutoff (t) is
chosen before the required gap-to-geodesic ratio accuracy. -/
theorem source_gap_geodesic_and_cap_good_windows_from_cap_law
    (t : ℝ≥0) (δ ρ η : ℝ) (hδ : 0 < δ) (hρ : 0 < ρ) (hη : 0 < η)
    (htail : Real.exp (-((t : ℝ)^2)) < η / 3) :
    ∃ E : (g : ℕ) → Set (G.Moduli g (n g) (fun _ => 0)),
      ∀ᶠ g in atTop, MeasurableSet (E g) ∧ wpProbability G g (n g) (E g) ≤ ENNReal.ofReal η ∧
        ∀ X ∉ E g, let hgeo := (commonBoundaryCheegerInf A X).toReal
          let cap := orderedPoint (originalCapScorePoint H X univ) 0
          0 < hgeo ∧ hgeo ≤ ρ ∧
          |sourceActualGap W hGraph g (n g) X / hgeo - 1 / Real.pi| ≤ δ ∧
          cap ≤ (t : ℝ≥0∞) ∧ cap.toReal = (2 * Real.pi * denseS P g (n g)) * hgeo := by
  obtain ⟨ζ, hζ₀, hζ₁, hζ⟩ := reciprocal_window_tolerance δ hδ
  have hz : 0 < (1-ζ : ℝ≥0) := tsub_pos_iff_lt.mpr hζ₁
  have heta : 0 < η/3 := by positivity
  let U : ℝ≥0 := (t+1)/(1-ζ)
  have hU : 0 < (U:ℝ) := NNReal.coe_pos.mpr (div_pos (by positivity) hz)
  let μ := fun g => wpProbability G g (n g)
  let V := fun g => {X : G.Moduli g (n g) (fun _ => 0) | capScoreCount H X (t:ℝ) univ = 0}
  have hV := (original_cap_void_probability_tendsto H n hn Q hQ hcap t).eventually_lt_const
    (show Real.exp (-((t:ℝ)^2)) < η/3 from htail)
  have hsub := WP.V5.Stage1.PruningRetainedStarComparison.persistence_subcubic P n hn hw
  obtain ⟨D, hDmeas, hD⟩ := subcubic_common_boundary_ratio_iff_cap_score
    A T AC Cuts MI RG n hn hsub U (η/3) hU heta
  obtain ⟨S, hSmeas, hSzero, hS⟩ := source_dense_spectrum_count_sandwich_from_m1
    A T AC Cuts B W hGraph R C MI RG hm1 n hn hw C₀ C₁ c hC₀ hC₁ hc hcδ U ζ hζ₀ hζ₁
  have hmass := hSzero.eventually_lt_const heta
  have hdiv : Tendsto (fun g => denseS P g (n g)) atTop atTop := by
    apply tendsto_atTop_mono' atTop _ (subcubic_epsilonS_tendsto P n hn hsub)
    filter_upwards [eventually_ge_atTop (1:ℕ),
      (dense_cusps_tendsto n hn).eventually_ge_atTop 2] with g hg hng
    have hp := dense_parameters_positive P g (n g) hg hng
    have he : denseEpsilon g (n g) ≤ 1 := by
      unfold denseEpsilon
      exact sub_le_self _ (div_nonneg hp.1.1.le Analysis.critical_x_pos.le)
    exact mul_le_of_le_one_left hp.2.2.2.2.le he
  have hP : 0 < physicalP := by unfold physicalP; positivity
  have hA : 0 < 2 * Real.pi * ρ := by positivity
  have hden := hdiv.eventually_gt_atTop (max (4*(U:ℝ)/physicalP) ((U:ℝ)/(2*Real.pi*ρ)))
  refine ⟨fun g => S g ∪ D g ∪ V g, ?_⟩
  filter_upwards [hV, hD, hS, hmass, hden, eventually_ge_atTop (1:ℕ),
    (dense_cusps_tendsto n hn).eventually_ge_atTop 2] with g hv hd hspec hs hbig hg hng
  let := wpProbability_isFinite G g (n g)
  have hsmass : μ g (S g) ≤ ENNReal.ofReal (η/3) := by
    simpa only [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)] using
      ENNReal.ofReal_le_ofReal hs.le
  have hvmass : μ g (V g) ≤ ENNReal.ofReal (η/3) := by
    simpa only [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)] using
      ENNReal.ofReal_le_ofReal hv.le
  have hVM : MeasurableSet (V g) := measurableSet_eq_fun
    (capScoreCount_measurable H g (n g) t univ) measurable_const
  refine ⟨((hSmeas g).union (hDmeas g)).union hVM, ?_, ?_⟩
  · calc
      _ ≤ μ g (S g ∪ D g) + μ g (V g) := measure_union_le _ _
      _ ≤ (ENNReal.ofReal (η/3) + ENNReal.ofReal (η/3)) + ENNReal.ofReal (η/3) :=
        add_le_add ((measure_union_le _ _).trans (add_le_add hsmass hd.1)) hvmass
      _ = _ := by
        rw [← ENNReal.ofReal_add heta.le heta.le, ← ENNReal.ofReal_add (by positivity) heta.le]
        ring_nf
  intro X hX
  have hXS : X ∉ S g := fun h => hX (Or.inl (Or.inl h))
  have hXD : X ∉ D g := fun h => hX (Or.inl (Or.inr h))
  have hXV : X ∉ V g := fun h => hX (Or.inr h)
  have hcount : 0 < (originalCapScorePoint H X univ).count ℝ≥0 (nnrealPrefixWindow t) := by
    rw [originalCapScorePoint_prefix_count H hg hng]
    exact Nat.pos_of_ne_zero hXV
  have heq : (1-ζ)*U = t+1 := by
    dsimp only [U]
    rw [mul_comm, div_mul_cancel₀ _ hz.ne']
  have hfirst : orderedPoint (originalCapScorePoint H X univ) 0 <
      (((1-ζ)*U : ℝ≥0) : ℝ≥0∞) := by
    rw [heq]
    exact ((orderedPoint_le_iff _ 0 t).mpr hcount).trans_lt
      (ENNReal.coe_lt_coe.mpr (by simp))
  have hSp := (dense_parameters_positive P g (n g) hg hng).2.2.2.2
  have hquarter : (U:ℝ)/(physicalP*denseS P g (n g)) < 1/4 := by
    apply (div_lt_iff₀ (mul_pos hP hSp)).mpr
    have hgu := (div_lt_iff₀ hP).mp ((le_max_left _ _).trans_lt hbig)
    linarith only [hgu]
  have hgeo : (U:ℝ)/(2*Real.pi*denseS P g (n g)) ≤ ρ := by
    apply (div_le_iff₀ (mul_pos (by positivity : 0 < 2*Real.pi) hSp)).mpr
    have hgu := (div_lt_iff₀ hA).mp ((le_max_right _ _).trans_lt hbig)
    nlinarith only [hgu]
  obtain ⟨hp, hgUpper, hlo, hhi⟩ := source_gap_geodesic_ratio_bounds A W hGraph R hg hng X U ζ hζ₁
    hquarter (hd.2 X hXD) (hspec X hXS) hfirst
  have hmul : (1 - ζ) * U ≤ U := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right
      (tsub_le_self : (1 - ζ : ℝ≥0) ≤ 1) U.property
  have hcapU := hfirst.trans_le (ENNReal.coe_le_coe.mpr hmul)
  exact ⟨hp, hgUpper.trans hgeo, hζ _ hlo hhi, (orderedPoint_le_iff _ 0 t).mpr hcount,
    (commonBoundaryCheegerInf_eq_first_cap_score A hg hng X U (hd.2 X hXD) hcapU).2⟩

/-- The common sample has a positive and arbitrarily small geodesic infimum
and the correct gap ratio off a single WP event of arbitrarily small probability. -/
theorem source_gap_geodesic_ratio_good_windows_from_cap_law
    (δ ρ η : ℝ) (hδ : 0 < δ) (hρ : 0 < ρ) (hη : 0 < η) :
    ∃ E : (g : ℕ) → Set (G.Moduli g (n g) (fun _ => 0)),
      ∀ᶠ g in atTop, MeasurableSet (E g) ∧ wpProbability G g (n g) (E g) ≤ ENNReal.ofReal η ∧
        ∀ X ∉ E g, let hgeo := (commonBoundaryCheegerInf A X).toReal
          0 < hgeo ∧ hgeo ≤ ρ ∧
          |sourceActualGap W hGraph g (n g) X / hgeo - 1 / Real.pi| ≤ δ := by
  have htail := Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0))
  obtain ⟨s, hs, htail⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (htail.eventually_lt_const (show 0 < η / 3 by positivity))).exists
  obtain ⟨E, hE⟩ := source_gap_geodesic_and_cap_good_windows_from_cap_law
    A T AC Cuts B W hGraph R C MI RG hm1 n hn hw C₀ C₁ c hC₀ hC₁ hc hcδ Q hQ hcap
    ⟨s, hs.le⟩ δ ρ η hδ hρ hη htail
  exact ⟨E, hE.mono fun g ⟨hMeas, hmass, hgood⟩ =>
    ⟨hMeas, hmass, fun X hX => ⟨(hgood X hX).1, (hgood X hX).2.1, (hgood X hX).2.2.1⟩⟩⟩


/-- The geodesic Cheeger ratio converges in original WP probability. The cap
Poisson limit and the original M.1 consequence feed the same-sample comparison. -/
theorem source_gap_geodesic_ratio_in_probability_of_cap_law
    (δ : ℝ) (hδ : 0 < δ) :
    Tendsto (fun g => wpProbability G g (n g)
      {X | δ < |sourceActualGap W hGraph g (n g) X /
        (commonBoundaryCheegerInf A X).toReal - 1 / Real.pi|}) atTop (𝓝 0) := by
  apply ENNReal.tendsto_nhds_zero.mpr
  intro e he
  by_cases ht : e = ∞
  · exact Eventually.of_forall (fun _ => ht ▸ le_top)
  have heR : 0 < e.toReal := ENNReal.toReal_pos he.ne' ht
  obtain ⟨E, hE⟩ := source_gap_geodesic_ratio_good_windows_from_cap_law A T AC Cuts B W hGraph R
    C MI RG hm1 n hn hw C₀ C₁ c hC₀ hC₁ hc hcδ Q hQ hcap δ 1 e.toReal hδ one_pos heR
  filter_upwards [hE] with g hg
  rw [← ENNReal.ofReal_toReal ht]
  refine (measure_mono (t := E g) ?_).trans hg.2.1
  intro X hX
  by_contra hm
  exact (not_lt_of_ge (hg.2.2 X hm).2.2) hX


/-- Transfer to an analytic Cheeger observable on these same source
surfaces, once its pointwise geometric comparison has been established.
The factor may be `1 + L H_geo` for any fixed nonnegative `L`. -/
theorem source_gap_analytic_ratio_in_probability_of_geodesic_comparison
    (analytic : ∀ g : ℕ, G.Moduli g (n g) (fun _ => 0) → ℝ) (L : ℝ) (hL : 0 ≤ L)
    (hcomparison : ∀ᶠ g in atTop, ∀ X,
      let hgeo := (commonBoundaryCheegerInf A X).toReal
      0 < hgeo → hgeo / (1 + L*hgeo) ≤ analytic g X ∧ analytic g X ≤ hgeo)
    (δ : ℝ) (hδ : 0 < δ) :
    Tendsto (fun g => wpProbability G g (n g)
      {X | δ < |sourceActualGap W hGraph g (n g) X / analytic g X - 1 / Real.pi|})
      atTop (𝓝 0) := by
  apply ENNReal.tendsto_nhds_zero.mpr
  intro e he
  by_cases ht : e = ∞
  · exact Eventually.of_forall (fun _ => ht ▸ le_top)
  have heR : 0 < e.toReal := ENNReal.toReal_pos he.ne' ht
  let m := 1 / Real.pi + δ/2
  have hm : 0 < m := by dsimp only [m]; positivity
  let D := 2*(1+m*L)
  have hD : 0 < D := by dsimp only [D]; positivity
  let ρ := δ / D
  have hρ : 0 < ρ := div_pos hδ hD
  obtain ⟨E, hE⟩ := source_gap_geodesic_ratio_good_windows_from_cap_law A T AC Cuts B W hGraph R
    C MI RG hm1 n hn hw C₀ C₁ c hC₀ hC₁ hc hcδ Q hQ hcap (δ/2) ρ e.toReal
    (half_pos hδ) hρ heR
  filter_upwards [hE, hcomparison] with g hg hcmp
  rw [← ENNReal.ofReal_toReal ht]
  refine (measure_mono (t := E g) ?_).trans hg.2.1
  intro X hX
  by_contra hbad
  let a := analytic g X
  let h := (commonBoundaryCheegerInf A X).toReal
  let b := sourceActualGap W hGraph g (n g) X
  let q := b/h
  let p := 1 / Real.pi
  obtain ⟨hh, hhρ, hq⟩ := hg.2.2 X hbad
  obtain ⟨hal, hau⟩ := hcmp X hh
  change 0 < h at hh
  change h ≤ ρ at hhρ
  change |q-p| ≤ δ/2 at hq
  change h/(1+L*h) ≤ a at hal
  change a ≤ h at hau
  change δ < |b/a-p| at hX
  have hdh : 0 < 1+L*h := by positivity
  have ha : 0 < a := (div_pos hh hdh).trans_le hal
  have hr₁ : 1 ≤ h/a := by
    exact (le_div_iff₀ ha).mpr (by simpa only [one_mul] using hau)
  have hr₂ : h/a ≤ 1+L*h := by
    exact (div_le_iff₀ ha).mpr (by rw [mul_comm]; exact (div_le_iff₀ hdh).mp hal)
  have hp : 0 ≤ p := by dsimp only [p]; positivity
  have hqm : |q| ≤ m := by
    calc
      _ = |q-p+p| := by rw [sub_add_cancel]
      _ ≤ |q-p|+|p| := abs_add_le _ _
      _ ≤ m := by
        rw [abs_of_nonneg hp]
        change _ ≤ p+δ/2
        linarith only [hq]
  have hhm : |h/a-1| ≤ L*ρ := by
    rw [abs_of_nonneg (sub_nonneg.mpr hr₁)]
    have hbound := mul_le_mul_of_nonneg_left hhρ hL
    linarith only [hr₂, hbound]
  have hmρ : m*(L*ρ) ≤ δ/2 := by
    change m*(L*(δ/D)) ≤ δ/2
    rw [← mul_div_assoc, ← mul_div_assoc]
    apply (div_le_iff₀ hD).mpr
    dsimp only [D]
    nlinarith only [hδ]
  have heq : b/a = q*(h/a) := by
    dsimp only [q]
    field_simp [hh.ne', ha.ne']
  apply (not_lt_of_ge ?_) hX
  rw [heq, show q*(h/a)-p = (q-p)+q*(h/a-1) by ring]
  calc
    _ ≤ |q-p|+|q*(h/a-1)| := abs_add_le _ _
    _ ≤ δ/2 + m*(L*ρ) := by
      rw [abs_mul]
      exact add_le_add hq (mul_le_mul hqm hhm (abs_nonneg _) hm.le)
    _ ≤ δ := by linarith only [hmρ]


omit hcap in
/-- The same-sample original geodesic ratio under (18.6), with the actual
cap limit supplied by P.1 and the Neumann step supplied by M.1. -/
theorem source_gap_geodesic_ratio_in_probability_from_m1
    (δ : ℝ) (hδ : 0 < δ) :
    Tendsto (fun g => wpProbability G g (n g)
      {X | δ < |sourceActualGap W hGraph g (n g) X /
        (commonBoundaryCheegerInf A X).toReal - 1 / Real.pi|}) atTop (𝓝 0) := by
  have hsub := WP.V5.Stage1.PruningRetainedStarComparison.persistence_subcubic P n hn hw
  exact source_gap_geodesic_ratio_in_probability_of_cap_law A T AC Cuts B W hGraph R C MI RG hm1
    n hn hw C₀ C₁ c hC₀ hC₁ hc hcδ Q hQ (original_cap_score_poisson H T C MI n hn hsub Q hQ)
    δ hδ

omit hcap in
/-- The analytic ratio follows after comparing the analytic observable on
the same surface with its common-boundary geodesic infimum. All statistical
inputs are supplied by P.1 and the existing spectral comparison from M.1. -/
theorem source_gap_analytic_ratio_in_probability_from_m1_of_comparison
    (analytic : ∀ g : ℕ, G.Moduli g (n g) (fun _ => 0) → ℝ) (L : ℝ) (hL : 0 ≤ L)
    (hcomparison : ∀ᶠ g in atTop, ∀ X,
      let hgeo := (commonBoundaryCheegerInf A X).toReal
      0 < hgeo → hgeo / (1 + L*hgeo) ≤ analytic g X ∧ analytic g X ≤ hgeo)
    (δ : ℝ) (hδ : 0 < δ) :
    Tendsto (fun g => wpProbability G g (n g)
      {X | δ < |sourceActualGap W hGraph g (n g) X / analytic g X - 1 / Real.pi|})
      atTop (𝓝 0) := by
  have hsub := WP.V5.Stage1.PruningRetainedStarComparison.persistence_subcubic P n hn hw
  exact source_gap_analytic_ratio_in_probability_of_geodesic_comparison
    A T AC Cuts B W hGraph R C MI RG hm1 n hn hw C₀ C₁ c hC₀ hC₁ hc hcδ Q hQ
    (original_cap_score_poisson H T C MI n hn hsub Q hQ) analytic L hL hcomparison δ hδ

omit hcap in
/-- The original BV ratio with the proved upper comparison already
installed. The only remaining Cheeger input is the local lower comparison
on the same source lift when the geodesic constant is finite and positive. -/
theorem source_gap_BV_ratio_in_probability_from_m1_of_lower_bound
    (hBVLower : ∀ᶠ g in atTop, ∀ X : G.Moduli g (n g) (fun _ => 0),
      let hgeo := (commonBoundaryCheegerInf A X).toReal
      0 < hgeo → (1 + hgeo⁻¹)⁻¹ ≤ (sourceActualBVCheeger W g (n g) X).toReal)
    (δ : ℝ) (hδ : 0 < δ) :
    Tendsto (fun g => wpProbability G g (n g)
      {X | δ < |sourceActualGap W hGraph g (n g) X /
        (sourceActualBVCheeger W g (n g) X).toReal - 1 / Real.pi|}) atTop (𝓝 0) := by
  refine source_gap_analytic_ratio_in_probability_from_m1_of_comparison A T AC Cuts B W hGraph R
    C MI RG hm1 n hn hw C₀ C₁ c hC₀ hC₁ hc hcδ Q hQ
    (fun g X => (sourceActualBVCheeger W g (n g) X).toReal) 1 zero_le_one ?_ δ hδ
  filter_upwards [hBVLower, eventually_ge_atTop (1 : ℕ),
    (dense_cusps_tendsto n hn).eventually_ge_atTop 2] with g hl hg hng
  intro X
  dsimp only
  intro hpos
  let geo := (commonBoundaryCheegerInf A X).toReal
  change 0 < geo at hpos
  have hfinite : commonBoundaryCheegerInf A X ≠ ∞ := by
    intro ht
    change 0 < (commonBoundaryCheegerInf A X).toReal at hpos
    rw [ht, ENNReal.toReal_top] at hpos
    exact (lt_irrefl 0) hpos
  have hst : WP.Stable g (n g) := by unfold WP.Stable; omega
  have hupper : sourceActualBVCheeger W g (n g) X ≤ commonBoundaryCheegerInf A X := by
    rw [sourceActualBVCheeger, dite_eq_left hst]
    exact WP.V5.Stage1.DenseCheeger.actualBVCheeger_le_commonBoundaryCheegerInf
      A AC.complete_domain X (sourceLift W g (n g) hst X)
  have hf : 1 + geo⁻¹ = (1 + geo) / geo := by
    field_simp [hpos.ne']
    exact add_comm _ _
  have he : (1 + geo⁻¹)⁻¹ = geo / (1 + 1*geo) := by rw [hf, inv_div, one_mul]
  exact ⟨he ▸ hl X hpos, ENNReal.toReal_mono hfinite hupper⟩

end Actual
end WP.V5.Stage1.PruningCapScoreComparison
