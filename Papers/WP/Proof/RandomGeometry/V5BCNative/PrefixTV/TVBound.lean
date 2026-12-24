import Papers.WP.Proof.RandomGeometry.V5BCNative.PrefixTV.TVIdentity

/-! Bounded source-only replay of already frozen actual tree proofs.
The canonical complete-side-tree source and normalizations are now genuinely
proved. Historical comments calling them ordinary inputs do not describe
the current mathematical closure; no such result is assumed here. -/


/-! Own common-mass deficit estimate and its actual RN lower-bound application.
The only hypotheses in the final bound are the normal scalar parameters and
the original fixed initial denominator bound, later supplied pointwise. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
namespace WP.V5.Brownian.BC.GrowingPrefixTV
open Common Common.Followup CompactCoefficient GrowingPrefixRN NativePrefixUniform

theorem prefixCapMeasure_mass_le_one (θ : SpineType) (N h : ℕ) :
    prefixCapMeasure θ.val N h univ≤1 := by
  let := prefix_probability θ h
  exact (Measure.le_iff.mp (prefixCapMeasure_le_base θ.val N h) univ MeasurableSet.univ).trans_eq measure_univ

theorem prefixTV_deficit_le_bad (θ : SpineType) (N : ℕ) (hN : 0 < N) (h : ℕ)
    (c : ℝ) (hc : 0≤c) (hc1 : c≤1) (B : Set (PrefixData h)) (hB : MeasurableSet B)
    (hgood : ∀ᵐ p ∂prefixMeasure h θ.val,p∉B → ENNReal.ofReal c≤prefixCapDensity θ.val N h p) :
    prefixTV θ N hN h≤(prefixMeasure h θ.val).real B+(1-c) := by
  let := prefix_probability θ h
  have hcap := prefixCapMeasure_mass_le_one θ N h
  have hcaptop : prefixCapMeasure θ.val N h univ≠⊤ := ne_top_of_le_ne_top (by simp) hcap
  have hlower : ENNReal.ofReal c*prefixMeasure h θ.val Bᶜ≤prefixCapMeasure θ.val N h univ := by
    rw [prefixCapMeasure,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
    calc
      _ = ∫⁻ p,(Bᶜ).indicator (fun _ => ENNReal.ofReal c) p ∂prefixMeasure h θ.val := by
        rw [lintegral_indicator hB.compl,lintegral_const,Measure.restrict_apply_univ]
      _ ≤ _ := by
        apply lintegral_mono_ae
        filter_upwards [hgood] with p hp
        by_cases hb : p∈B
        · rw [indicator_of_notMem (show p∉Bᶜ from not_not.mpr hb)]
          exact zero_le
        · rw [indicator_of_mem (show p∈Bᶜ from hb)]
          exact hp hb
  have hreal := ENNReal.toReal_mono hcaptop hlower
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hc] at hreal
  have hsum : (prefixMeasure h θ.val).real B+(prefixMeasure h θ.val).real Bᶜ=1 := by
    simpa only [probReal_univ] using measureReal_add_measureReal_compl (μ := prefixMeasure h θ.val) hB
  have hb0 : 0≤(prefixMeasure h θ.val).real B := ENNReal.toReal_nonneg
  have hTV := (prefixTV_bounds_common θ N hN h).2
  change c*(prefixMeasure h θ.val).real Bᶜ≤(prefixCapMeasure θ.val N h univ).toReal at hreal
  nlinarith [mul_nonneg (sub_nonneg.mpr hc1) hb0]

theorem prefixTV_bound_mass_error (θ : SpineType) (N : ℕ) (hN : 0 < N) (h : ℕ)
    (η : ℝ) (hη : 0<η) (hη1 : η<1)
    (hroot : normalizedTreeCoefficient N θ.val≤1+η) :
    prefixTV θ N hN h≤
      (prefixMeasure h θ.val).real {p | (1/2:ℝ)*(N:ℝ)≤(prefixMass h p:ℝ)}+
      (prefixMeasure h θ.val).real {p | η≤remainingError θ.val N h p}+
      (1-(1-η)/(1+η)) := by
  let A : Set (PrefixData h) := {p | (1/2:ℝ)*(N:ℝ)≤(prefixMass h p:ℝ)}
  let E : Set (PrefixData h) := {p | η≤remainingError θ.val N h p}
  have hA : MeasurableSet A := PrefixMassTail.measurableSet_prefixMass_ge h _
  have hE : MeasurableSet E := measurableSet_le measurable_const (measurable_remainingError θ.val N h)
  have hc : 0≤(1-η)/(1+η) := div_nonneg (by linarith) (by linarith)
  have hc1 : (1-η)/(1+η)≤1 := (div_le_one (by linarith : 0<1+η)).mpr (by linarith)
  have hg : ∀ᵐ p ∂prefixMeasure h θ.val,p∉A∪E →
      ENNReal.ofReal ((1-η)/(1+η))≤prefixCapDensity θ.val N h p := by
    filter_upwards [prefix_ae_admissible θ h] with p hp
    intro hbad
    have hm : ¬(1/2:ℝ)*(N:ℝ)≤(prefixMass h p:ℝ) := fun hh => hbad (Or.inl hh)
    have he : ¬η≤remainingError θ.val N h p := fun hh => hbad (Or.inr hh)
    have hNR : (0:ℝ)< N := by exact_mod_cast hN
    have hmR : (prefixMass h p:ℝ)<(N:ℝ) := by linarith
    have hmN : prefixMass h p< N := by exact_mod_cast hmR
    exact prefixRN_cap_lower θ N h hN p hp hmN η hη hη1 (le_of_lt (lt_of_not_ge he)) hroot
  have hbd := prefixTV_deficit_le_bad θ N hN h _ hc hc1 (A∪E) (hA.union hE) hg
  let := prefix_probability θ h
  have hu : (prefixMeasure h θ.val).real (A∪E)≤(prefixMeasure h θ.val).real A+(prefixMeasure h θ.val).real E := by
    have he := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _,measure_ne_top _ _⟩)
      (measure_union_le (μ := prefixMeasure h θ.val) A E)
    simpa only [measureReal_def,ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] using he
  exact hbd.trans (by dsimp [A,E] at *; linarith)

end WP.V5.Brownian.BC.GrowingPrefixTV


/-! For a FIXED initial type, the actual full-prefix TV at every depth is
asymptotically at most twice the actual mass-tail probability. This supplies
the original δ sqrt N statement as well as the o(sqrt N) consequence. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
namespace WP.V5.Brownian.BC.GrowingPrefixTV
open Common Common.Followup CompactCoefficient GrowingPrefixRN NativePrefixUniform

theorem normalized_initial_tendsto (θ : SpineType) :
    Tendsto (fun N : ℕ => normalizedTreeCoefficient N θ.val) atTop (𝓝 1) := by
  simpa only [normalizedTreeCoefficient,neg_div] using
    tree_coefficient_asymptotic_and_uniform_bound.1 θ.val θ.property

theorem eventually_all_depths_tv_le_twice_mass (θ : SpineType) :
    ∀ τ : ℝ,0<τ → ∀ᶠ N : ℕ in atTop,∀ hN : 0 < N,∀ h : ℕ,
      prefixTV θ N hN h≤
        2*(prefixMeasure h θ.val).real {p | (1/2:ℝ)*(N:ℝ)≤(prefixMass h p:ℝ)}+τ := by
  obtain ⟨D,hD,herrbound⟩ := remaining_error_probability_bound
  intro τ hτ
  let η : ℝ := min (τ/8) (1/2)
  have hη : 0<η := lt_min (by positivity) (by norm_num)
  have hη1 : η<1 := (min_le_right _ _).trans_lt (by norm_num)
  have hητ : η≤τ/8 := min_le_left _ _
  have hgap : 1-(1-η)/(1+η)≤τ/4 := by
    have he : 1-(1-η)/(1+η)=2*η/(1+η) := by field_simp; ring
    rw [he]
    have hd : 2*η/(1+η)≤2*η := (div_le_iff₀ (by linarith : 0<1+η)).mpr (by nlinarith [sq_nonneg η])
    exact hd.trans (by linarith)
  let ζ : ℝ := τ*η/(4*D*Real.pi)
  have hζ : 0<ζ := div_pos (mul_pos hτ hη) (by positivity)
  obtain ⟨K,hK⟩ := herrbound ζ hζ
  have hsmall : (ENNReal.ofReal ζ*(ENNReal.ofReal D*ENNReal.ofReal Real.pi))/ENNReal.ofReal η=
      ENNReal.ofReal (τ/4) := by
    rw [←ENNReal.ofReal_mul hD.le,←ENNReal.ofReal_mul hζ.le,←ENNReal.ofReal_div_of_pos hη]
    congr 1
    dsimp [ζ]
    field_simp
  have hroot := (Metric.tendsto_nhds.mp (normalized_initial_tendsto θ)) η hη
  filter_upwards [hroot,eventually_ge_atTop (2*K)] with N hrootN hNK
  intro hN h
  have hr : |normalizedTreeCoefficient N θ.val-1|<η := by simpa only [Real.dist_eq] using hrootN
  have hrootUpper : normalizedTreeCoefficient N θ.val≤1+η := by linarith [abs_lt.mp hr |>.2]
  have hTV := prefixTV_bound_mass_error θ N hN h η hη hη1 hrootUpper
  have hmass0 : 0≤(prefixMeasure h θ.val).real {p | (1/2:ℝ)*(N:ℝ)≤(prefixMass h p:ℝ)} := ENNReal.toReal_nonneg
  cases h with
  | zero =>
    have he : {p : PrefixData 0 | η≤remainingError θ.val N 0 p}=∅ := by
      ext p
      simp only [remainingError,prefixMass,prefixTerminal,Nat.sub_zero,mem_ofPred_eq,mem_empty_iff_false,iff_false]
      exact not_le.mpr hr
    rw [he,measureReal_empty] at hTV
    linarith
  | succ h =>
    let := prefix_probability θ (h+1)
    have hE := hK h θ N hNK η hη
    rw [hsmall] at hE
    have hER := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _,ENNReal.ofReal_ne_top⟩) hE
    rw [ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (show 0≤τ/4 by positivity)] at hER
    change (prefixMeasure (h+1) θ.val).real {p | η≤remainingError θ.val N (h+1) p}≤
      (prefixMeasure (h+1) θ.val).real {p | (1/2:ℝ)*(N:ℝ)≤(prefixMass (h+1) p:ℝ)}+τ/4 at hER
    linarith

end WP.V5.Brownian.BC.GrowingPrefixTV

