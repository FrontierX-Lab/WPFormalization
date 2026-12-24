import Papers.WP.Proof.RandomGeometry.V5BCNative.PrefixTV.RNCap
import Papers.WP.Proof.Probability.V5BrownianClassicalStatements

/-! Bounded source-only replay of already frozen actual tree proofs.
The canonical complete-side-tree source and normalizations are now genuinely
proved. Historical comments calling them ordinary inputs do not describe
the current mathematical closure; no such result is assumed here. -/


/-! Own common-submeasure bound for the EXISTING sup-events total variation
convention. No total-variation number is defined to equal a density loss. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
namespace WP.V5.Brownian.BC.RootTV

variable {E : Type*} [MeasurableSpace E]

theorem abs_event_difference_le_common (P Q : ProbabilityMeasure E) (η : Measure E)
    (hP : η≤P.toMeasure) (hQ : η≤Q.toMeasure) (A : Set E) (hA : MeasurableSet A) :
    |P.toMeasure.real A-Q.toMeasure.real A| ≤ 1-η.real univ := by
  let := isFiniteMeasure_of_le P.toMeasure hP
  have hPA : η.real A ≤ P.toMeasure.real A :=
    ENNReal.toReal_mono (measure_ne_top _ _) (Measure.le_iff.mp hP A hA)
  have hQA : η.real A ≤ Q.toMeasure.real A :=
    ENNReal.toReal_mono (measure_ne_top _ _) (Measure.le_iff.mp hQ A hA)
  have hPC : η.real Aᶜ ≤ P.toMeasure.real Aᶜ :=
    ENNReal.toReal_mono (measure_ne_top _ _) (Measure.le_iff.mp hP Aᶜ hA.compl)
  have hQC : η.real Aᶜ ≤ Q.toMeasure.real Aᶜ :=
    ENNReal.toReal_mono (measure_ne_top _ _) (Measure.le_iff.mp hQ Aᶜ hA.compl)
  have hsP := measureReal_add_measureReal_compl (μ := P.toMeasure) hA
  have hsQ := measureReal_add_measureReal_compl (μ := Q.toMeasure) hA
  have hsη := measureReal_add_measureReal_compl (μ := η) hA
  rw [probReal_univ] at hsP hsQ
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem totalVariation_bounds_common (P Q : ProbabilityMeasure E) (η : Measure E)
    (hP : η≤P.toMeasure) (hQ : η≤Q.toMeasure) :
    0 ≤ WP.V5.Brownian.Classical.totalVariationDistance P Q ∧
      WP.V5.Brownian.Classical.totalVariationDistance P Q ≤ 1-η.real univ := by
  let S : Set ℝ := {r | ∃ A : Set E, MeasurableSet A ∧ r=|P.toMeasure.real A-Q.toMeasure.real A|}
  have h0 : (0:ℝ)∈S := ⟨∅,MeasurableSet.empty,by simp⟩
  have hB : ∀ r∈S, r≤1-η.real univ := by
    rintro r ⟨A,hA,rfl⟩
    exact abs_event_difference_le_common P Q η hP hQ A hA
  have hbdd : BddAbove S := ⟨1-η.real univ,hB⟩
  exact ⟨le_csSup hbdd h0,csSup_le (Set.nonempty_of_mem h0) hB⟩

end WP.V5.Brownian.BC.RootTV


/-! The original full marked-prefix live/cemetery probabilities and their
literal common capped-density measure. TV remains the existing sup-events
definition, never a newly stipulated density deficit. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
namespace WP.V5.Brownian.BC.GrowingPrefixTV
open Common Common.Followup GrowingPrefixRN

theorem prefix_probability (θ : SpineType) (h : ℕ) : IsProbabilityMeasure (prefixMeasure h θ.val) := by
  obtain ⟨S⟩ := classical_spine_source_exists θ
  exact prefixMeasure_probability θ S h

def finitePrefixProbability (θ : SpineType) (N : ℕ) (hN : 0 < N) (h : ℕ) : ProbabilityMeasure (FullPrefixCarrier h) :=
  ⟨finiteActualPrefixLaw θ.val N h,finiteActualPrefixLaw_probability θ N h hN⟩

def infinitePrefixProbability (θ : SpineType) (h : ℕ) : ProbabilityMeasure (FullPrefixCarrier h) :=
  let := prefix_probability θ h
  ⟨(prefixMeasure h θ.val).map Sum.inr,by infer_instance⟩

def prefixCapDensity (θ : ℝ) (N h : ℕ) (p : PrefixData h) : ℝ≥0∞ := min (prefixRNDensity θ N h p) 1

def prefixCapMeasure (θ : ℝ) (N h : ℕ) : Measure (PrefixData h) :=
  (prefixMeasure h θ).withDensity (prefixCapDensity θ N h)

def fullPrefixCommon (θ : ℝ) (N h : ℕ) : Measure (FullPrefixCarrier h) :=
  (prefixCapMeasure θ N h).map Sum.inr

def prefixTV (θ : SpineType) (N : ℕ) (hN : 0 < N) (h : ℕ) : ℝ :=
  WP.V5.Brownian.Classical.totalVariationDistance
    (finitePrefixProbability θ N hN h) (infinitePrefixProbability θ h)

theorem measurable_prefixCapDensity (θ : ℝ) (N h : ℕ) : Measurable (prefixCapDensity θ N h) :=
  (measurable_prefixRNDensity θ N h).min measurable_const

theorem prefixCapMeasure_le_base (θ : ℝ) (N h : ℕ) : prefixCapMeasure θ N h≤prefixMeasure h θ := by
  calc
    _ ≤ (prefixMeasure h θ).withDensity (fun _ => 1) :=
      withDensity_mono (Eventually.of_forall (fun _ => min_le_right _ _))
    _ = _ := withDensity_one

theorem prefixCapMeasure_le_live (θ : ℝ) (N h : ℕ) :
    prefixCapMeasure θ N h≤(prefixMeasure h θ).withDensity (prefixRNDensity θ N h) :=
  withDensity_mono (Eventually.of_forall (fun _ => min_le_left _ _))

theorem fullPrefixCommon_le_finite (θ : SpineType) (N : ℕ) (hN : 0 < N) (h : ℕ) :
    fullPrefixCommon θ.val N h≤(finitePrefixProbability θ N hN h).toMeasure := by
  change fullPrefixCommon θ.val N h≤finiteActualPrefixLaw θ.val N h
  rw [finiteActualPrefixLaw,exact_prefix_RN θ N h]
  calc
    _ ≤ ((prefixMeasure h θ.val).withDensity (prefixRNDensity θ.val N h)).map Sum.inr :=
      Measure.map_mono (prefixCapMeasure_le_live θ.val N h) measurable_inr
    _ ≤ _ := Measure.le_iff.mpr (fun A hA => by
      rw [Measure.add_apply]
      exact le_add_right le_rfl)

theorem fullPrefixCommon_le_infinite (θ : SpineType) (N h : ℕ) :
    fullPrefixCommon θ.val N h≤(infinitePrefixProbability θ h).toMeasure :=
  Measure.map_mono (prefixCapMeasure_le_base θ.val N h) measurable_inr

theorem fullPrefixCommon_mass (θ : ℝ) (N h : ℕ) :
    fullPrefixCommon θ N h univ=prefixCapMeasure θ N h univ := by
  rw [fullPrefixCommon,Measure.map_apply measurable_inr MeasurableSet.univ,preimage_univ]

theorem prefixTV_bounds_common (θ : SpineType) (N : ℕ) (hN : 0 < N) (h : ℕ) :
    0≤prefixTV θ N hN h ∧ prefixTV θ N hN h≤1-(prefixCapMeasure θ.val N h univ).toReal := by
  have hbound := RootTV.totalVariation_bounds_common
    (finitePrefixProbability θ N hN h) (infinitePrefixProbability θ h) (fullPrefixCommon θ.val N h)
      (fullPrefixCommon_le_finite θ N hN h) (fullPrefixCommon_le_infinite θ N h)
  simpa only [prefixTV,measureReal_def,fullPrefixCommon_mass] using hbound

end WP.V5.Brownian.BC.GrowingPrefixTV


/-! Own equality for the existing sup-events TV. The attaining event is the
actual live set {RN<=1}; the original finite cemetery contributes no mass
there. This proves the paper's identity, not a new TV definition. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
namespace WP.V5.Brownian.BC.GrowingPrefixTV
open Common Common.Followup

def lowDensityEvent (θ : ℝ) (N h : ℕ) : Set (PrefixData h) := {p | prefixRNDensity θ N h p≤1}

theorem measurableSet_lowDensityEvent (θ : ℝ) (N h : ℕ) : MeasurableSet (lowDensityEvent θ N h) :=
  measurableSet_le (measurable_prefixRNDensity θ N h) measurable_const

theorem cap_low_event (θ : ℝ) (N h : ℕ) :
    prefixCapMeasure θ N h (lowDensityEvent θ N h)=
      (prefixMeasure h θ).withDensity (prefixRNDensity θ N h) (lowDensityEvent θ N h) := by
  rw [prefixCapMeasure,withDensity_apply _ (measurableSet_lowDensityEvent θ N h),
    withDensity_apply _ (measurableSet_lowDensityEvent θ N h)]
  apply setLIntegral_congr_fun (measurableSet_lowDensityEvent θ N h)
  intro p hp
  exact min_eq_left hp

theorem cap_high_event (θ : ℝ) (N h : ℕ) :
    prefixCapMeasure θ N h (lowDensityEvent θ N h)ᶜ=prefixMeasure h θ (lowDensityEvent θ N h)ᶜ := by
  rw [prefixCapMeasure,withDensity_apply _ (measurableSet_lowDensityEvent θ N h).compl]
  calc
    _ = ∫⁻ _ in (lowDensityEvent θ N h)ᶜ,(1:ℝ≥0∞) ∂prefixMeasure h θ := by
      apply setLIntegral_congr_fun (measurableSet_lowDensityEvent θ N h).compl
      intro p hp
      exact min_eq_right (le_of_lt (lt_of_not_ge hp))
    _ = _ := by rw [lintegral_one,Measure.restrict_apply_univ]

theorem finite_low_event (θ : SpineType) (N h : ℕ) :
    finiteActualPrefixLaw θ.val N h (Sum.inr '' lowDensityEvent θ.val N h)=
      prefixCapMeasure θ.val N h (lowDensityEvent θ.val N h) := by
  have hA := measurableSet_lowDensityEvent θ.val N h
  have hB : MeasurableSet (Sum.inr '' lowDensityEvent θ.val N h : Set (FullPrefixCarrier h)) := hA.inr_image
  have hpre : (Sum.inr : PrefixData h→FullPrefixCarrier h) ⁻¹' (Sum.inr '' lowDensityEvent θ.val N h)=lowDensityEvent θ.val N h := by
    ext p
    simp
  have hd : (Measure.dirac (Sum.inl () : FullPrefixCarrier h)) (Sum.inr '' lowDensityEvent θ.val N h)=0 :=
    (dirac_eq_zero_iff_not_mem hB).mpr (by simp)
  rw [finiteActualPrefixLaw,Measure.add_apply,Measure.map_apply measurable_inr hB,hpre,Measure.smul_apply,hd]
  simp only [smul_eq_mul,mul_zero,add_zero]
  rw [exact_prefix_RN θ N h,cap_low_event]

theorem infinite_low_event (θ : SpineType) (N h : ℕ) :
    (infinitePrefixProbability θ h).toMeasure (Sum.inr '' lowDensityEvent θ.val N h)=
      prefixMeasure h θ.val (lowDensityEvent θ.val N h) := by
  change ((prefixMeasure h θ.val).map Sum.inr) (Sum.inr '' lowDensityEvent θ.val N h)=_
  rw [Measure.map_apply measurable_inr (measurableSet_lowDensityEvent θ.val N h).inr_image]
  congr 1
  ext p
  simp

theorem actual_prefix_tv_identity (θ : SpineType) (N : ℕ) (hN : 0 < N) (h : ℕ) :
    prefixTV θ N hN h=1-(prefixCapMeasure θ.val N h univ).toReal := by
  let := prefix_probability θ h
  let := isFiniteMeasure_of_le (prefixMeasure h θ.val) (prefixCapMeasure_le_base θ.val N h)
  let A := lowDensityEvent θ.val N h
  let B : Set (FullPrefixCarrier h) := Sum.inr '' A
  have hA : MeasurableSet A := measurableSet_lowDensityEvent θ.val N h
  have hB : MeasurableSet B := hA.inr_image
  let P := finitePrefixProbability θ N hN h
  let Q := infinitePrefixProbability θ h
  have hbase : (prefixMeasure h θ.val).real A+(prefixMeasure h θ.val).real Aᶜ=1 := by
    simpa only [probReal_univ] using measureReal_add_measureReal_compl (μ := prefixMeasure h θ.val) hA
  have hcap := measureReal_add_measureReal_compl (μ := prefixCapMeasure θ.val N h) hA
  have hlow : P.toMeasure.real B=(prefixCapMeasure θ.val N h).real A :=
    congrArg ENNReal.toReal (finite_low_event θ N h)
  have hhigh : (prefixCapMeasure θ.val N h).real Aᶜ=(prefixMeasure h θ.val).real Aᶜ :=
    congrArg ENNReal.toReal (cap_high_event θ.val N h)
  have hQ : Q.toMeasure.real B=(prefixMeasure h θ.val).real A :=
    congrArg ENNReal.toReal (infinite_low_event θ N h)
  have hdifference : 1-(prefixCapMeasure θ.val N h univ).toReal=Q.toMeasure.real B-P.toMeasure.real B := by
    change 1-(prefixCapMeasure θ.val N h).real univ=Q.toMeasure.real B-P.toMeasure.real B
    linarith
  let S : Set ℝ := {r | ∃ E : Set (FullPrefixCarrier h),MeasurableSet E ∧ r=|P.toMeasure.real E-Q.toMeasure.real E|}
  have hbdd : BddAbove S := by
    refine ⟨1-(prefixCapMeasure θ.val N h univ).toReal,?_⟩
    rintro r ⟨E,hE,rfl⟩
    have hh := RootTV.abs_event_difference_le_common P Q (fullPrefixCommon θ.val N h)
      (fullPrefixCommon_le_finite θ N hN h) (fullPrefixCommon_le_infinite θ N h) E hE
    simpa only [measureReal_def,fullPrefixCommon_mass] using hh
  have hmem : |P.toMeasure.real B-Q.toMeasure.real B|∈S := ⟨B,hB,rfl⟩
  have hsup : |P.toMeasure.real B-Q.toMeasure.real B|≤prefixTV θ N hN h := le_csSup hbdd hmem
  apply le_antisymm (prefixTV_bounds_common θ N hN h).2
  rw [hdifference]
  exact (le_abs_self (Q.toMeasure.real B-P.toMeasure.real B)).trans (by simpa only [abs_sub_comm] using hsup)


theorem actual_prefix_tv_expectation_identity (θ : SpineType) (N : ℕ) (hN : 0 < N) (h : ℕ) :
    prefixTV θ N hN h=1-∫ p,(min (prefixRNDensity θ.val N h p) 1).toReal ∂prefixMeasure h θ.val := by
  have hi := integral_toReal (μ := prefixMeasure h θ.val) (measurable_prefixCapDensity θ.val N h).aemeasurable
    (Eventually.of_forall (fun p => lt_of_le_of_lt (min_le_right (prefixRNDensity θ.val N h p) 1) (by simp)))
  rw [actual_prefix_tv_identity θ N hN h,prefixCapMeasure,withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ]
  exact congrArg (fun t : ℝ => 1-t) hi.symm

end WP.V5.Brownian.BC.GrowingPrefixTV

