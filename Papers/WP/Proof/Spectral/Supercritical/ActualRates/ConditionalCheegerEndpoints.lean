import Papers.WP.Proof.Spectral.Supercritical.ActualRates.CanonicalArbitraryGenus
import Papers.WP.Proof.Spectral.Supercritical.ActualRates.GeodesicGapRatio
import Papers.WP.Proof.Spectral.Supercritical.ActualRates.SublinearScale
import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningNativeDenseConsequences
import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningM1TerminalInputs

/-! The spectral endpoints with the original relaxed-perimeter Cheeger
denominator. The finite-cut comparison and the classical Cheeger lower
comparison are explicit inputs on the original source surfaces. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v w z

namespace WP.V5.Stage1.SupercriticalActualRates

open Filter Set MeasureTheory WP WP.External WP.Probability WP.RandomGeometry
open WP.V5.DenseGeometry WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.AmbientSpectral
open WP.External.ShortActualCutRealizationGeometry WP.External.ShortFillingGeometry
open WP.External.HyperbolicPacking WP.V5.Stage1.ActualPointProcessMatching
open WP.V5.Stage1.PruningCapScoreComparison WP.V5.EndpointCuts
open WP.V5.Task2.CriticalMoving.Next WP.V5.Task2.CriticalMoving.Wrappers
open WP.Spectral.RelativeGeodesic WP.V5.EndpointWaists WP.V5.DenseCapCount
open WP.V5.Local.BorderedSource WP.V5.DenseShifts
open scoped NNReal ENNReal _root_.Topology

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {B : SourceBundle A hc}

/-- The lower Cheeger comparison used in §§17–18, on the same complete
surface and the same source lift as the spectral gap. Applying the cited
smooth Cheeger comparison requires its identification with this BV infimum. -/
def SourceBVCheegerLowerComparison (W : ClassicalWPSource B) : Prop :=
  ∀ (g n : ℕ), WP.Stable g n → ∀ X : G.Moduli g n (fun _ => 0),
    let h := (commonBoundaryCheegerInf A X).toReal
    0 < h → h / (1 + h) ≤ (sourceActualBVCheeger W g n X).toReal

/-- Convergence in WP probability of the original gap divided by the original
relaxed-perimeter Cheeger constant. -/
def SourceBVCheegerRatioConverges
    (W : ClassicalWPSource B) (hGraph : SourceGraphCertificates W) (gs ns : ℕ → ℕ) : Prop :=
  ∀ δ : ℝ, 0 < δ →
    Tendsto (fun i => wpProbability G (gs i) (ns i)
      {X | δ < |sourceActualGap W hGraph (gs i) (ns i) X /
        (sourceActualBVCheeger W (gs i) (ns i) X).toReal - 1 / Real.pi|})
      atTop (𝓝 0)

private theorem sourceBV_upper (W : ClassicalWPSource B) {g n : ℕ}
    (hs : WP.Stable g n) (X : G.Moduli g n (fun _ => 0)) :
    sourceActualBVCheeger W g n X ≤ commonBoundaryCheegerInf A X := by
  rw [sourceActualBVCheeger, dite_eq_left hs]
  exact WP.V5.Stage1.DenseCheeger.actualBVCheeger_le_commonBoundaryCheegerInf
    A hc X (sourceLift W g n hs X)

private theorem ratio_error_le {b a h δ : ℝ} (hδ : 0 < δ)
    (h₀ : 0 < h) (ha₁ : h / (1 + h) ≤ a) (ha₂ : a ≤ h)
    (hh : h ≤ δ / (2 * (1 + (1 / Real.pi + δ / 2))))
    (hq : |b / h - 1 / Real.pi| ≤ δ / 2) :
    |b / a - 1 / Real.pi| ≤ δ := by
  let p : ℝ := 1 / Real.pi
  let m := p + δ / 2
  let ρ := δ / (2 * (1 + m))
  let q := b / h
  change h ≤ ρ at hh
  change |q - p| ≤ δ / 2 at hq
  have hm : 0 < m := by dsimp [m, p]; positivity
  have hD : 0 < 2 * (1 + m) := by positivity
  have hden : 0 < 1 + h := by positivity
  have ha : 0 < a := (div_pos h₀ hden).trans_le ha₁
  have hratio₁ : 1 ≤ h / a := (le_div_iff₀ ha).mpr (by simpa using ha₂)
  have hratio₂ : h / a ≤ 1 + h := by
    apply (div_le_iff₀ ha).mpr
    rw [mul_comm]
    exact (div_le_iff₀ hden).mp ha₁
  have hdiff : |h / a - 1| ≤ ρ := by
    rw [abs_of_nonneg (sub_nonneg.mpr hratio₁)]
    linarith only [hratio₂, hh]
  have hp : 0 ≤ p := by dsimp [p]; positivity
  have hqm : |q| ≤ m := by
    calc
      |q| = |q - p + p| := by rw [sub_add_cancel]
      _ ≤ |q - p| + |p| := abs_add_le _ _
      _ ≤ m := by rw [abs_of_nonneg hp]; dsimp [m]; linarith only [hq]
  have hmρ : m * ρ ≤ δ / 2 := by
    dsimp only [ρ]
    rw [← mul_div_assoc]
    exact (div_le_iff₀ hD).mpr (by nlinarith only [hδ])
  have heq : b / a = q * (h / a) := by
    dsimp [q]
    field_simp [h₀.ne', ha.ne']
  change |b / a - p| ≤ δ
  rw [heq, show q * (h / a) - p = (q - p) + q * (h / a - 1) by ring]
  calc
    _ ≤ |q - p| + |q * (h / a - 1)| := abs_add_le _ _
    _ ≤ δ / 2 + m * ρ := by
      rw [abs_mul]
      exact add_le_add hq (mul_le_mul hqm hdiff (abs_nonneg _) hm.le)
    _ ≤ δ := by linarith only [hmρ]

/-- The finite-cut comparison and the classical lower Cheeger inequality give
the ratio clause of (17.3) throughout the original bounded-density regime,
including along arbitrary genus and cusp sequences. -/
theorem source_supercritical_BV_ratio_of_finite_cut_m1
    (T : MulticurveTopology.{u,v,w,z} G H) (AC : AmbientCurveCompatibility A T)
    (Cuts : ActualCutRealizationData A T AC.complete_domain)
    {SB : SourceBundle A AC.complete_domain} (W : ClassicalWPSource SB)
    (hGraph : SourceGraphCertificates W) (Reg : SpectralClassicalRegularity W hGraph)
    (C : CollarGeometry G H T) (MI : MirzakhaniIntegration G H T)
    (RG : MulticurveRestrictionGeometry G H T) (hm1 : SourceFiniteCutM1 A T AC)
    (hLower : SourceBVCheegerLowerComparison W)
    (gs ns : ℕ → ℕ) (hRegime : SupercriticalRegime gs ns) :
    SourceBVCheegerRatioConverges W hGraph gs ns := by
  intro δ hδ
  obtain ⟨hg, hfast, M, hM, hbound⟩ := hRegime
  refine supercritical_genus_reindex (fun g n => wpProbability G g n
    {X | δ < |sourceActualGap W hGraph g n X /
      (sourceActualBVCheeger W g n X).toReal - 1 / Real.pi|}) 0 ?_
    gs ns hg hfast M hM hbound
  intro n hn M' hM' hd
  let ρ := δ / (2 * (1 + (1 / Real.pi + δ / 2)))
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hGeo := source_supercritical_gap_geodesic_ratio_in_probability A T AC Cuts W hGraph Reg
    C MI RG hm1 n hn M' hM' hd (δ / 2) (half_pos hδ)
  have hSmall := source_supercritical_geodesic_cheeger_tendsto_zero_in_probability A T AC Cuts
    C MI RG n hn M' hM' hd ρ hρ
  have hsum := hGeo.add hSmall
  rw [zero_add] at hsum
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
  · exact Eventually.of_forall fun _ => zero_le
  filter_upwards [eventually_ge_atTop (1 : ℕ), WP.Spectral.fast_cusps_eventually_two n hn]
    with g hg₁ hn₂
  have hs : WP.Stable g (n g) := by unfold WP.Stable; omega
  refine (measure_mono ?_).trans (measure_union_le _ _)
  intro X hX
  by_contra hbad
  rw [Set.mem_union, not_or, Set.mem_ofPred_eq, Set.mem_ofPred_eq, not_lt, not_lt] at hbad
  set h := (commonBoundaryCheegerInf A X).toReal
  set a := (sourceActualBVCheeger W g (n g) X).toReal
  have hfinite : commonBoundaryCheegerInf A X ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hbad.2
  have hUpper : a ≤ h := ENNReal.toReal_mono hfinite (sourceBV_upper W hs X)
  have hsmall : h ≤ ρ := by
    simpa only [ENNReal.toReal_ofReal hρ.le] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hbad.2
  change δ < |sourceActualGap W hGraph g (n g) X / a - 1 / Real.pi| at hX
  have herror : |sourceActualGap W hGraph g (n g) X / a - 1 / Real.pi| ≤ δ := by
    rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := commonBoundaryCheegerInf A X)) with hz | hp
    · change (0 : ℝ) = h at hz
      have ha : a = 0 := le_antisymm (hUpper.trans hz.ge) ENNReal.toReal_nonneg
      have hgeo := hbad.1
      change |sourceActualGap W hGraph g (n g) X / h - 1 / Real.pi| ≤ δ / 2 at hgeo
      rw [← hz] at hgeo
      rw [ha]
      exact hgeo.trans (half_le_self hδ.le)
    · exact ratio_error_le hδ hp (hLower g (n g) hs X hp) hUpper hsmall hbad.1
  exact herror.not_gt hX

/-- Both statements in (17.3) on the original WP surfaces and source gap. -/
theorem source_supercritical_gap_and_BV_ratio_of_finite_cut_m1
    (T : MulticurveTopology.{u,v,w,z} G H) (AC : AmbientCurveCompatibility A T)
    (Cuts : ActualCutRealizationData A T AC.complete_domain)
    {SB : SourceBundle A AC.complete_domain} (W : ClassicalWPSource SB)
    (hGraph : SourceGraphCertificates W) (Reg : SpectralClassicalRegularity W hGraph)
    (S : SpectralGeometry H) (R : AmbientSpectralRealization A S)
    (C : CollarGeometry G H T) (MI : MirzakhaniIntegration G H T)
    (RG : MulticurveRestrictionGeometry G H T) (hm1 : SourceFiniteCutM1 A T AC)
    (hLower : SourceBVCheegerLowerComparison W)
    (gs ns : ℕ → ℕ) (hRegime : SupercriticalRegime gs ns) :
    (∀ t : ℝ, 0 ≤ t →
      Tendsto (fun i => wpProbability G (gs i) (ns i)
        {X | t < supercriticalScale P (gs i) (ns i) * sourceActualGap W hGraph (gs i) (ns i) X})
        atTop (𝓝 (ENNReal.ofReal (Real.exp (-t^2))))) ∧
      SourceBVCheegerRatioConverges W hGraph gs ns :=
  ⟨(source_native_supercritical_spectral_and_survival_arbitrary_genus_of_finite_cut_m1
      A T AC Cuts W hGraph S R C MI RG hm1 gs ns hRegime).2,
    source_supercritical_BV_ratio_of_finite_cut_m1 T AC Cuts W hGraph Reg C MI RG
      hm1 hLower gs ns hRegime⟩

private theorem native_source_spectrum_Ag_eq_certified
    (W : ClassicalWPSource B) (hGraph : SourceGraphCertificates W)
    (Reg : SpectralClassicalRegularity W hGraph)
    (S : SpectralGeometry H) (R : AmbientSpectralRealization A S)
    (g n : ℕ) :
    nativeSourceSpectrumPointAg W hGraph S R g n =
      sourceDenseSpectrumPointAg W hGraph Reg g n :=
  funext (native_source_spectrum_point_Ag_eq W hGraph S R Reg g n)

/-- The original supercritical spectral theorem, including the sparse
normalization and both conclusions for the actual spectral gap. -/
theorem source_native_supercritical_spectrum_of_finite_cut_m1
    (T : MulticurveTopology.{u,v,w,z} G H) (AC : AmbientCurveCompatibility A T)
    (Cuts : ActualCutRealizationData A T AC.complete_domain)
    {SB : SourceBundle A AC.complete_domain} (W : ClassicalWPSource SB)
    (hGraph : SourceGraphCertificates W) (Reg : SpectralClassicalRegularity W hGraph)
    (S : SpectralGeometry H) (R : AmbientSpectralRealization A S)
    (C : CollarGeometry G H T) (MI : MirzakhaniIntegration G H T)
    (RG : MulticurveRestrictionGeometry G H T) (hm1 : SourceFiniteCutM1 A T AC)
    (hLower : SourceBVCheegerLowerComparison W)
    (gs ns : ℕ → ℕ) (hRegime : SupercriticalRegime gs ns) :
    (∃ hν : IsFiniteMeasureOnCompacts supercriticalIntensity,
      letI := hν
      ∃ Q : ProbabilityMeasure (PointMeasure ℝ≥0),
        IsPoissonPointProcessLawAllFinite ℝ≥0 supercriticalIntensity Q ∧
        LawConverges (fun i => wpProbability G (gs i) (ns i))
          (fun i => sourceDenseSpectrumPointAg W hGraph Reg (gs i) (ns i)) Q id) ∧
    (∀ t : ℝ, 0 ≤ t →
      Tendsto (fun i => wpProbability G (gs i) (ns i)
        {X | t < supercriticalScale P (gs i) (ns i) * sourceActualGap W hGraph (gs i) (ns i) X})
        atTop (𝓝 (ENNReal.ofReal (Real.exp (-t^2))))) ∧
    SourceBVCheegerRatioConverges W hGraph gs ns ∧
    (Tendsto (fun i => (ns i : ℝ) / (gs i : ℝ)) atTop (𝓝 0) →
      Tendsto (fun i => supercriticalScale P (gs i) (ns i) /
        (Real.pi * (ns i : ℝ) / (2 * Real.sqrt (2 * (gs i : ℝ))))) atTop (𝓝 1)) := by
  obtain ⟨hLaw, hSurvival⟩ :=
    source_native_supercritical_spectral_and_survival_arbitrary_genus_of_finite_cut_m1
      A T AC Cuts W hGraph S R C MI RG hm1 gs ns hRegime
  refine ⟨?_, hSurvival, source_supercritical_BV_ratio_of_finite_cut_m1
    T AC Cuts W hGraph Reg C MI RG hm1 hLower gs ns hRegime, ?_⟩
  · simpa only [native_source_spectrum_Ag_eq_certified W hGraph Reg S R] using hLaw
  · intro hsub
    refine supercritical_scale_sublinear_arbitrary_genus P gs ns hRegime.1 ?_ hsub
    refine tendsto_atTop.2 fun k => ?_
    filter_upwards [(hRegime.2.1).eventually_ge_atTop (k : ℝ),
      hRegime.1.eventually_ge_atTop 1] with i hfast hgenus
    have hgenusR : (1 : ℝ) ≤ (gs i : ℝ) := by exact_mod_cast hgenus
    have hsqrt : 1 ≤ Real.sqrt (gs i : ℝ) := by
      simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hgenusR
    exact_mod_cast hfast.trans (div_le_self (Nat.cast_nonneg _) hsqrt)

private theorem dense_cut_constant_lt : 2 * Real.pi * (1 / (4 * Real.pi)) < 1 := by
  have h : 2 * Real.pi * (1 / (4 * Real.pi)) = 1 / 2 := by
    field_simp [Real.pi_ne_zero]
    ring
  rw [h]
  norm_num

/-- The dense gap ratio uses the same Poisson law as the native spectral
endpoint and the same BV Cheeger constant as in (17.3). -/
theorem source_dense_BV_ratio_of_finite_cut_m1
    (T : MulticurveTopology.{u,v,w,z} G H) (AC : AmbientCurveCompatibility A T)
    (Cuts : ActualCutRealizationData A T AC.complete_domain)
    {SB : SourceBundle A AC.complete_domain} (W : ClassicalWPSource SB)
    (hGraph : SourceGraphCertificates W) (Reg : SpectralClassicalRegularity W hGraph)
    (C : CollarGeometry G H T) (MI : MirzakhaniIntegration G H T)
    (RG : MulticurveRestrictionGeometry G H T) (hm1 : SourceFiniteCutM1 A T AC)
    (hLower : SourceBVCheegerLowerComparison W)
    (n : ℕ → ℕ) (hn : DenseGrowth n) (hw : PersistenceWindow P n)
    (Q : ProbabilityMeasure (PointMeasure ℝ≥0))
    (hQ : IsPoissonPointProcessLaw ℝ≥0 quadraticLengthIntensity Q) :
    SourceBVCheegerRatioConverges W hGraph id n := by
  apply source_gap_BV_ratio_in_probability_from_m1_of_lower_bound A T AC Cuts SB W hGraph Reg
    C MI RG hm1 n hn hw 1 8 (1 / (4 * Real.pi)) one_pos le_rfl (by positivity)
    dense_cut_constant_lt Q hQ
  filter_upwards [eventually_ge_atTop (1 : ℕ), (dense_cusps_tendsto n hn).eventually_ge_atTop 2]
    with g hg hk
  intro X
  dsimp only
  intro hp
  have hs : WP.Stable g (n g) := by unfold WP.Stable; omega
  convert hLower g (n g) hs X hp using 1
  rw [show 1 + ((commonBoundaryCheegerInf A X).toReal)⁻¹ =
      (1 + (commonBoundaryCheegerInf A X).toReal) / (commonBoundaryCheegerInf A X).toReal by
    field_simp [hp.ne']
    ring, inv_div]

/-- The actual gap and the actual BV Cheeger constant have the same first
all-mark cap score on the original WP sample, with joint error tending to
zero in probability. This is the coupled Cheeger transfer in Appendix Q.5. -/
theorem source_dense_gap_and_BV_cheeger_match_first_cap_of_finite_cut_m1
    (T : MulticurveTopology.{u,v,w,z} G H) (AC : AmbientCurveCompatibility A T)
    (Cuts : ActualCutRealizationData A T AC.complete_domain)
    {SB : SourceBundle A AC.complete_domain} (W : ClassicalWPSource SB)
    (hGraph : SourceGraphCertificates W) (Reg : SpectralClassicalRegularity W hGraph)
    (C : CollarGeometry G H T) (MI : MirzakhaniIntegration G H T)
    (RG : MulticurveRestrictionGeometry G H T) (hm1 : SourceFiniteCutM1 A T AC)
    (hLower : SourceBVCheegerLowerComparison W)
    (n : ℕ → ℕ) (hn : DenseGrowth n) (hw : PersistenceWindow P n)
    (Q : ProbabilityMeasure (PointMeasure ℝ≥0))
    (hQ : IsPoissonPointProcessLaw ℝ≥0 quadraticLengthIntensity Q)
    (δ : ℝ) (hδ : 0 < δ) :
    Tendsto (fun g => wpProbability G g (n g)
      {X | let cap := (orderedPoint (originalCapScorePoint H X univ) 0).toReal
        δ < max |(physicalP * denseS P g (n g)) * sourceActualGap W hGraph g (n g) X - cap|
          |(2 * Real.pi * denseS P g (n g)) * (sourceActualBVCheeger W g (n g) X).toReal - cap|})
      atTop (𝓝 0) := by
  apply ENNReal.tendsto_nhds_zero.mpr
  intro e he
  by_cases ht : e = ∞
  · exact Eventually.of_forall (fun _ => ht ▸ le_top)
  have heR : 0 < e.toReal := ENNReal.toReal_pos he.ne' ht
  have htail := Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0))
  obtain ⟨s, hs, htail⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (htail.eventually_lt_const (show 0 < e.toReal / 3 by positivity))).exists
  let t : ℝ≥0 := ⟨s, hs.le⟩
  let d := δ / (Real.pi * ((t : ℝ) + 1))
  let ρ := δ / ((t : ℝ) + 1)
  have hdDen : 0 < Real.pi * ((t : ℝ) + 1) := by positivity
  have hρDen : 0 < (t : ℝ) + 1 := by positivity
  have hsub := WP.V5.Stage1.PruningRetainedStarComparison.persistence_subcubic P n hn hw
  have hcap := original_cap_score_poisson H T C MI n hn hsub Q hQ
  obtain ⟨E, hE⟩ := source_gap_geodesic_and_cap_good_windows_from_cap_law
    A T AC Cuts SB W hGraph Reg C MI RG hm1 n hn hw 1 8 (1 / (4 * Real.pi))
    one_pos le_rfl (by positivity) dense_cut_constant_lt Q hQ hcap t d ρ e.toReal
    (div_pos hδ hdDen) (div_pos hδ hρDen) heR htail
  filter_upwards [hE, eventually_ge_atTop (1 : ℕ), (dense_cusps_tendsto n hn).eventually_ge_atTop 2]
    with g hg hg₁ hn₂
  rw [← ENNReal.ofReal_toReal ht]
  refine (measure_mono (t := E g) ?_).trans hg.2.1
  intro X hX
  by_contra hbad
  obtain ⟨hp, hsmall, hq, hcapLe, hcapEq⟩ := hg.2.2 X hbad
  let h := (commonBoundaryCheegerInf A X).toReal
  let a := (sourceActualBVCheeger W g (n g) X).toReal
  let b := sourceActualGap W hGraph g (n g) X
  let S := denseS P g (n g)
  let D := 2 * Real.pi * S
  let cap := (orderedPoint (originalCapScorePoint H X univ) 0).toReal
  change 0 < h at hp
  change h ≤ ρ at hsmall
  change |b / h - 1 / Real.pi| ≤ d at hq
  change cap = D * h at hcapEq
  change δ < max |(physicalP * S) * b - cap| |D * a - cap| at hX
  have hstable : WP.Stable g (n g) := by unfold WP.Stable; omega
  have hfinite : commonBoundaryCheegerInf A X ≠ ∞ := by
    intro htop
    simp [h, htop] at hp
  have hUpper : a ≤ h := ENNReal.toReal_mono hfinite (sourceBV_upper W hstable X)
  have hLower' : h / (1 + h) ≤ a := hLower g (n g) hstable X hp
  have hD : 0 ≤ D := mul_nonneg (by positivity)
    (dense_parameters_positive P g (n g) hg₁ hn₂).2.2.2.2.le
  have hcapPos : 0 ≤ cap := ENNReal.toReal_nonneg
  have hcapR : cap ≤ (t : ℝ) + 1 := by
    have hle : cap ≤ (t : ℝ) := ENNReal.toReal_mono ENNReal.coe_ne_top hcapLe
    linarith
  apply (not_lt_of_ge (max_le ?_ ?_)) hX
  · have heq : (physicalP * S) * b - cap = (Real.pi * cap) * (b / h - 1 / Real.pi) := by
      rw [hcapEq]
      dsimp only [D, physicalP]
      field_simp [Real.pi_ne_zero, hp.ne']
    rw [heq, abs_mul, abs_of_nonneg (mul_nonneg Real.pi_pos.le hcapPos)]
    calc
      _ ≤ (Real.pi * ((t : ℝ) + 1)) * d :=
        mul_le_mul (mul_le_mul_of_nonneg_left hcapR Real.pi_pos.le) hq
          (abs_nonneg _) hdDen.le
      _ = δ := by
        dsimp only [d]
        rw [← mul_div_assoc, mul_div_cancel_left₀ _ hdDen.ne']
  · have hsub : h - a ≤ h * h := by
      refine (sub_le_sub_left hLower' h).trans ?_
      have heq : h - h / (1 + h) = h * h / (1 + h) := by
        field_simp [show 1 + h ≠ 0 by linarith] <;> ring
      rw [heq]
      exact div_le_self (mul_nonneg hp.le hp.le) (by linarith)
    calc
      |D * a - cap| = D * (h - a) := by
        rw [hcapEq, ← mul_sub, abs_mul, abs_of_nonneg hD,
          abs_of_nonpos (sub_nonpos.mpr hUpper), neg_sub]
      _ ≤ D * (h * h) := mul_le_mul_of_nonneg_left hsub hD
      _ = cap * h := by rw [hcapEq]; ring
      _ ≤ ((t : ℝ) + 1) * ρ := mul_le_mul hcapR hsmall hp.le hρDen.le
      _ = δ := by
        dsimp only [ρ]
        rw [← mul_div_assoc, mul_div_cancel_left₀ _ hρDen.ne']

/-- Both PS packages use the same actual scaled point measure and the same
dilation on the original source. -/
private theorem native_source_dense_spectrum_eq_certified
    (W : ClassicalWPSource B) (hGraph : SourceGraphCertificates W)
    (Reg : SpectralClassicalRegularity W hGraph)
    (S : SpectralGeometry H) (R : AmbientSpectralRealization A S)
    (g n : ℕ) :
    nativeSourceDenseSpectrumPoint W hGraph S R g n =
      sourceDenseSpectrumPoint W hGraph Reg g n := by
  funext X
  by_cases h : 1 ≤ g ∧ 2 ≤ n
  · have hs : WP.Stable g n := by unfold WP.Stable; omega
    rw [nativeSourceDenseSpectrumPoint, sourceDenseSpectrumPoint, dite_eq_left h, dite_eq_left h]
    dsimp only
    rw [native_source_spectrum_point_Ag_eq W hGraph S R Reg g n X,
      sourceDenseSpectrumPointAg_eq_source W hGraph Reg g n h.1 h.2 X hs]
  · rw [nativeSourceDenseSpectrumPoint, sourceDenseSpectrumPoint, dite_eq_right h, dite_eq_right h]

/-- Theorem 18.3 with both original spectral scales, the void probability,
the ratio with the actual BV denominator, and every fixed initial list. -/
theorem source_native_dense_persistence_of_finite_cut_m1
    (T : MulticurveTopology.{u,v,w,z} G H) (AC : AmbientCurveCompatibility A T)
    (Cuts : ActualCutRealizationData A T AC.complete_domain)
    {SB : SourceBundle A AC.complete_domain} (W : ClassicalWPSource SB)
    (hGraph : SourceGraphCertificates W) (Reg : SpectralClassicalRegularity W hGraph)
    (S : SpectralGeometry H) (R : AmbientSpectralRealization A S)
    (Slices : ClassicalBorderedSlices W) (C : CollarGeometry G H T)
    (MI : MirzakhaniIntegration G H T) (RG : MulticurveRestrictionGeometry G H T)
    (hm1 : SourceFiniteCutM1 A T AC) (hLower : SourceBVCheegerLowerComparison W)
    (n : ℕ → ℕ) (hn : DenseGrowth n) (hw : PersistenceWindow P n) :
    ∃ Q : ProbabilityMeasure (PointMeasure ℝ≥0),
      IsPoissonPointProcessLaw ℝ≥0 quadraticLengthIntensity Q ∧
      LawConverges (fun g => wpProbability G g (n g))
        (fun g => sourceDenseSpectrumPoint W hGraph Reg g (n g)) Q id ∧
      LawConverges (fun g => wpProbability G g (n g))
        (fun g => sourceDenseSpectrumPointAg W hGraph Reg g (n g)) Q id ∧
      (∀ t : ℝ, 0 ≤ t →
        Tendsto (fun g => wpProbability G g (n g)
          {X | t < supercriticalScale P g (n g) * sourceActualGap W hGraph g (n g) X})
          atTop (𝓝 (ENNReal.ofReal (Real.exp (-t^2))))) ∧
      SourceBVCheegerRatioConverges W hGraph id n ∧
      ∀ r : ℕ,
        LawConverges (fun g => wpProbability G g (n g))
          (fun g X (i : Fin r) =>
            (orderedPoint (sourceDenseSpectrumPoint W hGraph Reg g (n g) X) i.val).toReal)
          Q (fun ξ (i : Fin r) => (orderedPoint ξ i.val).toReal) ∧
        LawConverges (fun g => wpProbability G g (n g))
          (fun g X (i : Fin r) =>
            (orderedPoint (sourceDenseSpectrumPointAg W hGraph Reg g (n g) X) i.val).toReal)
          Q (fun ξ (i : Fin r) => (orderedPoint ξ i.val).toReal) := by
  obtain ⟨Q, hQ, hPS, hAg, hSurvival, hRanks⟩ :=
    source_native_dense_spectral_consequences AC Cuts W hGraph S R Slices C MI RG hm1 n hn hw
  refine ⟨Q, hQ, ?_, ?_, hSurvival,
    source_dense_BV_ratio_of_finite_cut_m1 T AC Cuts W hGraph Reg C MI RG hm1 hLower n hn hw Q hQ,
    ?_⟩
  · simpa only [native_source_dense_spectrum_eq_certified W hGraph Reg S R] using hPS
  · simpa only [native_source_spectrum_Ag_eq_certified W hGraph Reg S R] using hAg
  · simpa only [native_source_dense_spectrum_eq_certified W hGraph Reg S R,
      native_source_spectrum_Ag_eq_certified W hGraph Reg S R] using hRanks

/-- Both original gap conclusions in (17.3), under the explicit Step 4 assumption. -/
theorem source_supercritical_gap_and_BV_ratio_of_assumed_step4
    (T : MulticurveTopology.{u,v,w,z} G H) (AC : AmbientCurveCompatibility A T)
    (Cuts : ActualCutRealizationData A T AC.complete_domain)
    {SB : SourceBundle A AC.complete_domain} (W : ClassicalWPSource SB)
    (hGraph : SourceGraphCertificates W) (Reg : SpectralClassicalRegularity W hGraph)
    (S : SpectralGeometry H) (R : AmbientSpectralRealization A S)
    (C : CollarGeometry G H T) (MI : MirzakhaniIntegration G H T)
    (RG : MulticurveRestrictionGeometry G H T) (hSard : WP.External.Classical.ScalarPlanarSard)
    (hStep4 : SourceFiniteCutM1Step4 A T AC)
    (hLocal : SourceFiniteCutM1InputsAfterPlacement A T AC)
    (hLower : SourceBVCheegerLowerComparison W)
    (gs ns : ℕ → ℕ) (hRegime : SupercriticalRegime gs ns) :
    (∀ t : ℝ, 0 ≤ t →
      Tendsto (fun i => wpProbability G (gs i) (ns i)
        {X | t < supercriticalScale P (gs i) (ns i) * sourceActualGap W hGraph (gs i) (ns i) X})
        atTop (𝓝 (ENNReal.ofReal (Real.exp (-t^2))))) ∧
      SourceBVCheegerRatioConverges W hGraph gs ns :=
  source_supercritical_gap_and_BV_ratio_of_finite_cut_m1
    T AC Cuts W hGraph Reg S R C MI RG (sourceFiniteCutM1_of_assumed_step4 A T AC hSard hStep4 hLocal)
    hLower gs ns hRegime

/-- The original supercritical spectrum, gap and sparse normalization under Step 4. -/
theorem source_native_supercritical_spectrum_of_assumed_step4
    (T : MulticurveTopology.{u,v,w,z} G H) (AC : AmbientCurveCompatibility A T)
    (Cuts : ActualCutRealizationData A T AC.complete_domain)
    {SB : SourceBundle A AC.complete_domain} (W : ClassicalWPSource SB)
    (hGraph : SourceGraphCertificates W) (Reg : SpectralClassicalRegularity W hGraph)
    (S : SpectralGeometry H) (R : AmbientSpectralRealization A S)
    (C : CollarGeometry G H T) (MI : MirzakhaniIntegration G H T)
    (RG : MulticurveRestrictionGeometry G H T) (hSard : WP.External.Classical.ScalarPlanarSard)
    (hStep4 : SourceFiniteCutM1Step4 A T AC)
    (hLocal : SourceFiniteCutM1InputsAfterPlacement A T AC)
    (hLower : SourceBVCheegerLowerComparison W)
    (gs ns : ℕ → ℕ) (hRegime : SupercriticalRegime gs ns) :
    (∃ hν : IsFiniteMeasureOnCompacts supercriticalIntensity,
      letI := hν
      ∃ Q : ProbabilityMeasure (PointMeasure ℝ≥0),
        IsPoissonPointProcessLawAllFinite ℝ≥0 supercriticalIntensity Q ∧
        LawConverges (fun i => wpProbability G (gs i) (ns i))
          (fun i => sourceDenseSpectrumPointAg W hGraph Reg (gs i) (ns i)) Q id) ∧
    (∀ t : ℝ, 0 ≤ t →
      Tendsto (fun i => wpProbability G (gs i) (ns i)
        {X | t < supercriticalScale P (gs i) (ns i) * sourceActualGap W hGraph (gs i) (ns i) X})
        atTop (𝓝 (ENNReal.ofReal (Real.exp (-t^2))))) ∧
    SourceBVCheegerRatioConverges W hGraph gs ns ∧
    (Tendsto (fun i => (ns i : ℝ) / (gs i : ℝ)) atTop (𝓝 0) →
      Tendsto (fun i => supercriticalScale P (gs i) (ns i) /
        (Real.pi * (ns i : ℝ) / (2 * Real.sqrt (2 * (gs i : ℝ))))) atTop (𝓝 1)) :=
  source_native_supercritical_spectrum_of_finite_cut_m1
    T AC Cuts W hGraph Reg S R C MI RG (sourceFiniteCutM1_of_assumed_step4 A T AC hSard hStep4 hLocal)
    hLower gs ns hRegime

/-- The original joint first-cap comparison under the explicit Step 4 assumption. -/
theorem source_dense_gap_and_BV_cheeger_match_first_cap_of_assumed_step4
    (T : MulticurveTopology.{u,v,w,z} G H) (AC : AmbientCurveCompatibility A T)
    (Cuts : ActualCutRealizationData A T AC.complete_domain)
    {SB : SourceBundle A AC.complete_domain} (W : ClassicalWPSource SB)
    (hGraph : SourceGraphCertificates W) (Reg : SpectralClassicalRegularity W hGraph)
    (C : CollarGeometry G H T) (MI : MirzakhaniIntegration G H T)
    (RG : MulticurveRestrictionGeometry G H T) (hSard : WP.External.Classical.ScalarPlanarSard)
    (hStep4 : SourceFiniteCutM1Step4 A T AC)
    (hLocal : SourceFiniteCutM1InputsAfterPlacement A T AC)
    (hLower : SourceBVCheegerLowerComparison W)
    (n : ℕ → ℕ) (hn : DenseGrowth n) (hw : PersistenceWindow P n)
    (Q : ProbabilityMeasure (PointMeasure ℝ≥0))
    (hQ : IsPoissonPointProcessLaw ℝ≥0 quadraticLengthIntensity Q)
    (δ : ℝ) (hδ : 0 < δ) :
    Tendsto (fun g => wpProbability G g (n g)
      {X | let cap := (orderedPoint (originalCapScorePoint H X univ) 0).toReal
        δ < max |(physicalP * denseS P g (n g)) * sourceActualGap W hGraph g (n g) X - cap|
          |(2 * Real.pi * denseS P g (n g)) * (sourceActualBVCheeger W g (n g) X).toReal - cap|})
      atTop (𝓝 0) :=
  source_dense_gap_and_BV_cheeger_match_first_cap_of_finite_cut_m1
    T AC Cuts W hGraph Reg C MI RG (sourceFiniteCutM1_of_assumed_step4 A T AC hSard hStep4 hLocal)
    hLower n hn hw Q hQ δ hδ

/-- The original dense limit at both scales with the explicit Step 4 assumption. -/
theorem source_native_dense_persistence_of_assumed_step4
    (T : MulticurveTopology.{u,v,w,z} G H) (AC : AmbientCurveCompatibility A T)
    (Cuts : ActualCutRealizationData A T AC.complete_domain)
    {SB : SourceBundle A AC.complete_domain} (W : ClassicalWPSource SB)
    (hGraph : SourceGraphCertificates W) (Reg : SpectralClassicalRegularity W hGraph)
    (S : SpectralGeometry H) (R : AmbientSpectralRealization A S)
    (Slices : ClassicalBorderedSlices W) (C : CollarGeometry G H T)
    (MI : MirzakhaniIntegration G H T) (RG : MulticurveRestrictionGeometry G H T)
    (hSard : WP.External.Classical.ScalarPlanarSard)
    (hStep4 : SourceFiniteCutM1Step4 A T AC)
    (hLocal : SourceFiniteCutM1InputsAfterPlacement A T AC)
    (hLower : SourceBVCheegerLowerComparison W)
    (n : ℕ → ℕ) (hn : DenseGrowth n) (hw : PersistenceWindow P n) :
    ∃ Q : ProbabilityMeasure (PointMeasure ℝ≥0),
      IsPoissonPointProcessLaw ℝ≥0 quadraticLengthIntensity Q ∧
      LawConverges (fun g => wpProbability G g (n g))
        (fun g => sourceDenseSpectrumPoint W hGraph Reg g (n g)) Q id ∧
      LawConverges (fun g => wpProbability G g (n g))
        (fun g => sourceDenseSpectrumPointAg W hGraph Reg g (n g)) Q id ∧
      (∀ t : ℝ, 0 ≤ t →
        Tendsto (fun g => wpProbability G g (n g)
          {X | t < supercriticalScale P g (n g) * sourceActualGap W hGraph g (n g) X})
          atTop (𝓝 (ENNReal.ofReal (Real.exp (-t^2))))) ∧
      SourceBVCheegerRatioConverges W hGraph id n ∧
      ∀ r : ℕ,
        LawConverges (fun g => wpProbability G g (n g))
          (fun g X (i : Fin r) =>
            (orderedPoint (sourceDenseSpectrumPoint W hGraph Reg g (n g) X) i.val).toReal)
          Q (fun ξ (i : Fin r) => (orderedPoint ξ i.val).toReal) ∧
        LawConverges (fun g => wpProbability G g (n g))
          (fun g X (i : Fin r) =>
            (orderedPoint (sourceDenseSpectrumPointAg W hGraph Reg g (n g) X) i.val).toReal)
          Q (fun ξ (i : Fin r) => (orderedPoint ξ i.val).toReal) :=
  source_native_dense_persistence_of_finite_cut_m1
    T AC Cuts W hGraph Reg S R Slices C MI RG (sourceFiniteCutM1_of_assumed_step4 A T AC hSard hStep4 hLocal)
    hLower n hn hw

end WP.V5.Stage1.SupercriticalActualRates
