import Papers.WP.Proof.Spectral.RegularizedVariationComponents.UnweightJordan

/-! Actual mutually singular locally finite Radon parts obtained by
unweighting the time-one finite Jordan decomposition. -/
noncomputable section
set_option autoImplicit false
open Set MeasureTheory
open scoped NNReal ENNReal
namespace WP.V5.Stage1.RegularizedHeat.WeightedJordan

def localJordanPair (p : WP.Probability.RadonDifferencePair ℝ≥0)
    (hp : Integrable (fun x : ℝ≥0 => Real.exp (-1 * (x : ℝ))) p.1.toMeasure)
    (hn : Integrable (fun x : ℝ≥0 => Real.exp (-1 * (x : ℝ))) p.2.toMeasure) :
    WP.Probability.RadonDifferencePair ℝ≥0 :=
  let s := weightedSigned p 1 hp hn
  let μ := weightedMeasure s.toJordanDecomposition.posPart (-1)
  let ν := weightedMeasure s.toJordanDecomposition.negPart (-1)
  let _instLocalPositive : IsLocallyFiniteMeasure μ :=
    Measure.isLocallyFiniteMeasure_of_le (unweightedJordan_positive_le p hp hn)
  let _instLocalNegative : IsLocallyFiniteMeasure ν :=
    Measure.isLocallyFiniteMeasure_of_le (unweightedJordan_negative_le p hp hn)
  (⟨μ, inferInstance, inferInstance⟩, ⟨ν, inferInstance, inferInstance⟩)

theorem localJordanPair_le (p : WP.Probability.RadonDifferencePair ℝ≥0)
    (hp : Integrable (fun x : ℝ≥0 => Real.exp (-1 * (x : ℝ))) p.1.toMeasure)
    (hn : Integrable (fun x : ℝ≥0 => Real.exp (-1 * (x : ℝ))) p.2.toMeasure) :
    (localJordanPair p hp hn).1.toMeasure ≤ p.1.toMeasure ∧
      (localJordanPair p hp hn).2.toMeasure ≤ p.2.toMeasure :=
  ⟨unweightedJordan_positive_le p hp hn, unweightedJordan_negative_le p hp hn⟩

theorem localJordanPair_mutuallySingular (p : WP.Probability.RadonDifferencePair ℝ≥0)
    (hp : Integrable (fun x : ℝ≥0 => Real.exp (-1 * (x : ℝ))) p.1.toMeasure)
    (hn : Integrable (fun x : ℝ≥0 => Real.exp (-1 * (x : ℝ))) p.2.toMeasure) :
    (localJordanPair p hp hn).1.toMeasure ⟂ₘ (localJordanPair p hp hn).2.toMeasure := by
  have h := (weightedSigned p 1 hp hn).toJordanDecomposition.mutuallySingular
  exact h.mono_ac (withDensity_absolutelyContinuous _ _) (withDensity_absolutelyContinuous _ _)

theorem weightedCompactTest_zero (F : CompactlySupportedContinuousMap ℝ≥0 ℝ) :
    weightedCompactTest 0 F = F := by
  ext x
  simp [weightedCompactTest]

theorem weightedCompactTest_add (t u : ℝ) (F : CompactlySupportedContinuousMap ℝ≥0 ℝ) :
    weightedCompactTest t (weightedCompactTest u F) = weightedCompactTest (t + u) F := by
  ext x
  change Real.exp (-t * (x : ℝ)) * (Real.exp (-u * (x : ℝ)) * F x) = _
  rw [← mul_assoc, ← Real.exp_add]
  congr 2
  ring

theorem weightedCompactTest_inverse (t : ℝ) (F : CompactlySupportedContinuousMap ℝ≥0 ℝ) :
    weightedCompactTest t (weightedCompactTest (-t) F) = F := by
  rw [weightedCompactTest_add, add_neg_cancel, weightedCompactTest_zero]

theorem localJordanPair_pairing (p : WP.Probability.RadonDifferencePair ℝ≥0)
    (hp : Integrable (fun x : ℝ≥0 => Real.exp (-1 * (x : ℝ))) p.1.toMeasure)
    (hn : Integrable (fun x : ℝ≥0 => Real.exp (-1 * (x : ℝ))) p.2.toMeasure)
    (F : CompactlySupportedContinuousMap ℝ≥0 ℝ) :
    WP.Probability.radonDifferencePairing ℝ≥0 (localJordanPair p hp hn) F =
      WP.Probability.radonDifferencePairing ℝ≥0 p F := by
  let s := weightedSigned p 1 hp hn
  have he : WP.Probability.radonDifferencePairing ℝ≥0 (localJordanPair p hp hn) F =
      ∫ᵛ x, weightedCompactTest (-1) F x ∂<•s := by
    rw [signed_integral_Jordan]
    change (∫ x, F x ∂weightedMeasure s.toJordanDecomposition.posPart (-1)) -
      (∫ x, F x ∂weightedMeasure s.toJordanDecomposition.negPart (-1)) = _
    rw [weightedMeasure_integral, weightedMeasure_integral]
    rfl
  calc
    _ = _ := he
    _ = WP.Probability.radonDifferencePairing ℝ≥0 p
        (weightedCompactTest 1 (weightedCompactTest (-1) F)) :=
      weightedSigned_pairing p 1 hp hn (weightedCompactTest (-1) F)
    _ = _ := by rw [weightedCompactTest_inverse]

theorem localJordanPair_represents (p : WP.Probability.RadonDifferencePair ℝ≥0)
    (hp : Integrable (fun x : ℝ≥0 => Real.exp (-1 * (x : ℝ))) p.1.toMeasure)
    (hn : Integrable (fun x : ℝ≥0 => Real.exp (-1 * (x : ℝ))) p.2.toMeasure) :
    WP.Probability.LocallyFiniteSignedRadonMeasure.ofDifference ℝ≥0 (localJordanPair p hp hn) =
      WP.Probability.LocallyFiniteSignedRadonMeasure.ofDifference ℝ≥0 p := by
  apply WP.Probability.LocallyFiniteSignedRadonMeasure.pairing_ext
  intro F
  exact localJordanPair_pairing p hp hn F

theorem localJordanPair_heat_integrable (p : WP.Probability.RadonDifferencePair ℝ≥0)
    (hp : Integrable (fun x : ℝ≥0 => Real.exp (-1 * (x : ℝ))) p.1.toMeasure)
    (hn : Integrable (fun x : ℝ≥0 => Real.exp (-1 * (x : ℝ))) p.2.toMeasure)
    (t : ℝ)
    (htp : Integrable (fun x : ℝ≥0 => Real.exp (-t * (x : ℝ))) p.1.toMeasure)
    (htn : Integrable (fun x : ℝ≥0 => Real.exp (-t * (x : ℝ))) p.2.toMeasure) :
    Integrable (fun x : ℝ≥0 => Real.exp (-t * (x : ℝ))) (localJordanPair p hp hn).1.toMeasure ∧
      Integrable (fun x : ℝ≥0 => Real.exp (-t * (x : ℝ))) (localJordanPair p hp hn).2.toMeasure :=
  ⟨htp.mono_measure (localJordanPair_le p hp hn).1,
    htn.mono_measure (localJordanPair_le p hp hn).2⟩

theorem radon_sum_locally_finite (μ ν : WP.Probability.LocallyFiniteRadonMeasure ℝ≥0) :
    IsLocallyFiniteMeasure (μ.toMeasure + ν.toMeasure) := by
  refine ⟨fun x => ?_⟩
  obtain ⟨U, hU, hμ⟩ := μ.locallyFinite.finiteAtNhds x
  obtain ⟨V, hV, hν⟩ := ν.locallyFinite.finiteAtNhds x
  refine ⟨U ∩ V, Filter.inter_mem hU hV, ?_⟩
  rw [Measure.add_apply]
  exact ENNReal.add_lt_top.mpr ⟨(measure_mono inter_subset_left).trans_lt hμ,
    (measure_mono inter_subset_right).trans_lt hν⟩

theorem radonPair_jordan_minimal (p q : WP.Probability.RadonDifferencePair ℝ≥0)
    (hp : p.1.toMeasure ⟂ₘ p.2.toMeasure)
    (heq : WP.Probability.LocallyFiniteSignedRadonMeasure.ofDifference ℝ≥0 p =
      WP.Probability.LocallyFiniteSignedRadonMeasure.ofDifference ℝ≥0 q) :
    p.1.toMeasure ≤ q.1.toMeasure ∧ p.2.toMeasure ≤ q.2.toMeasure := by
  have hsum : p.1.toMeasure + q.2.toMeasure = q.1.toMeasure + p.2.toMeasure := by
    let _instLeftFinite := radon_sum_locally_finite p.1 q.2
    let _instRightFinite := radon_sum_locally_finite q.1 p.2
    apply Measure.ext_of_integral_eq_on_compactlySupported
    intro F
    have hInt (r : WP.Probability.LocallyFiniteRadonMeasure ℝ≥0) :
        Integrable (fun x => F x) r.toMeasure := by
      simpa only [CompactlySupportedContinuousMap.coe_toContinuousMap] using
        F.continuous.integrable_of_hasCompactSupport (μ := r.toMeasure) F.hasCompactSupport
    have h := congrArg (fun m : WP.Probability.LocallyFiniteSignedRadonMeasure ℝ≥0 =>
      WP.Probability.LocallyFiniteSignedRadonMeasure.pairing ℝ≥0 m F) heq
    change (∫ x, F x ∂p.1.toMeasure) - (∫ x, F x ∂p.2.toMeasure) =
      (∫ x, F x ∂q.1.toMeasure) - (∫ x, F x ∂q.2.toMeasure) at h
    rw [integral_add_measure (hInt _) (hInt _), integral_add_measure (hInt _) (hInt _)]
    linarith
  have hpr : p.1.toMeasure.restrict hp.nullSetᶜ = p.1.toMeasure :=
    Measure.restrict_eq_self_of_ae_mem (by
      simpa only [ae_iff, compl_def, mem_ofPred_eq, not_not, ofPred_mem_eq] using
        hp.measure_nullSet)
  have hnr : p.2.toMeasure.restrict hp.nullSet = p.2.toMeasure :=
    Measure.restrict_eq_self_of_ae_mem (by
      simpa only [ae_iff, compl_def] using hp.measure_compl_nullSet)
  constructor
  · have h := congrArg (fun μ : Measure ℝ≥0 => μ.restrict hp.nullSetᶜ) hsum
    rw [Measure.restrict_add, Measure.restrict_add, hp.restrict_compl_nullSet,
      add_zero, hpr] at h
    calc
      p.1.toMeasure ≤ p.1.toMeasure + q.2.toMeasure.restrict hp.nullSetᶜ :=
        Measure.le_add_right le_rfl
      _ = q.1.toMeasure.restrict hp.nullSetᶜ := h
      _ ≤ q.1.toMeasure := Measure.restrict_le_self
  · have h := congrArg (fun μ : Measure ℝ≥0 => μ.restrict hp.nullSet) hsum
    rw [Measure.restrict_add, Measure.restrict_add, hp.restrict_nullSet,
      zero_add, hnr] at h
    calc
      p.2.toMeasure ≤ q.1.toMeasure.restrict hp.nullSet + p.2.toMeasure :=
        Measure.le_add_left le_rfl
      _ = q.2.toMeasure.restrict hp.nullSet := h.symm
      _ ≤ q.2.toMeasure := Measure.restrict_le_self

theorem locallyFiniteRadonMeasure_ext
    (μ ν : WP.Probability.LocallyFiniteRadonMeasure ℝ≥0) (h : μ.toMeasure = ν.toMeasure) :
    μ = ν := by
  cases μ
  cases ν
  cases h
  rfl

theorem radonPair_jordan_unique (p q : WP.Probability.RadonDifferencePair ℝ≥0)
    (hp : p.1.toMeasure ⟂ₘ p.2.toMeasure) (hq : q.1.toMeasure ⟂ₘ q.2.toMeasure)
    (heq : WP.Probability.LocallyFiniteSignedRadonMeasure.ofDifference ℝ≥0 p =
      WP.Probability.LocallyFiniteSignedRadonMeasure.ofDifference ℝ≥0 q) : p = q := by
  have h := radonPair_jordan_minimal p q hp heq
  have h' := radonPair_jordan_minimal q p hq heq.symm
  apply Prod.ext
  · exact locallyFiniteRadonMeasure_ext _ _ (le_antisymm h.1 h'.1)
  · exact locallyFiniteRadonMeasure_ext _ _ (le_antisymm h.2 h'.2)

end WP.V5.Stage1.RegularizedHeat.WeightedJordan
