import Papers.WP.Proof.Spectral.Supercritical.ActualRates.PhysicalSpectrumTransfer
import Papers.WP.Proof.Spectral.Huang.AmbientFullMultiplicity.Measure
import Papers.WP.Proof.Spectral.Huang.LowEnergyTailTransfer.Counter
import Papers.WP.Proof.Probability.FinitePoissonPointMeasure

/-! The actual full positive subquarter list supplies a measurable §17
spectral point measure before any spectral splitting is introduced. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
universe u v w

namespace WP.V5.Stage1.SupercriticalActualRates

open WP WP.External WP.External.HyperbolicPacking
open WP.V5.DenseGeometry WP.V5.DenseCapCount WP.V5.Spectral.FullMultiplicity WP.V5.Spectral.LowEnergyTailTransfer
open WP.V5.Stage1.PruningCapScoreComparison WP.V5.AmbientSpectral
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Joint WP.V5.Task2.CriticalMoving.Next WP.V5.Task2.CriticalMoving.Wrappers
open WP.Probability Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal NNReal _root_.Topology CompactlySupported

private theorem actual_low_energy_total_eq_real (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (hC : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph Γ)) :
    ActualOperator.lowEnergyMeasure Γ hC univ = ActualOperator.lowSpectrum Γ hC univ := by
  classical
  let A := ActualOperator.laplacian Γ hC
  let f (e : ℝ) := if 0 < e ∧ e < 1/4 then PartialSpectral.multiplicity A e else 0
  rw [ActualOperator.lowEnergyMeasure,ActualOperator.lowSpectrum,
    PartialSpectral.positiveSubquarterMeasure,Measure.sum_apply _ MeasurableSet.univ,
    Measure.sum_apply _ MeasurableSet.univ]
  have hf : Function.support f ⊆ Ico (0:ℝ) (1/4) := by
    intro e he
    by_cases h : 0 < e ∧ e < 1/4
    · exact ⟨h.1.le,h.2⟩
    · exact (he (by simp only [f,ite_eq_right h])).elim
  calc
    _ = ∑' e : ActualOperator.LowEnergy, f e.val := by
      apply tsum_congr
      intro e
      have ht := e.property.2
      by_cases he : 0 < e.val
      · simp only [f,ite_eq_left he,ite_eq_left (And.intro he ht),Measure.smul_apply,
          Measure.dirac_apply_of_mem (mem_univ _),smul_eq_mul,mul_one,A]
      · simp only [f,ite_eq_right he,ite_eq_right (fun h : 0 < e.val ∧ e.val < 1/4 => he h.1)]
        simp
    _ = ∑' e : ℝ, f e := tsum_subtype_eq_of_support_subset hf
    _ = _ := by
      apply tsum_congr
      intro e
      by_cases he : 0 < e ∧ e < 1/4
      · simp only [f,ite_eq_left he,Measure.smul_apply,Measure.dirac_apply_of_mem (mem_univ _),smul_eq_mul,mul_one,A]
      · simp only [f,ite_eq_right he]
        simp

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {B : SourceBundle A hc}
  (W : ClassicalWPSource B) (hGraph : SourceGraphCertificates W)
  (S : SpectralGeometry H) (R : AmbientSpectralRealization A S)

include W hGraph R in
theorem source_subquarter_index_finite {g n : ℕ} (hs : WP.Stable g n)
    (X : G.Moduli g n (fun _ => 0)) : Finite (SubquarterIndex S X) := by
  by_contra h
  let : Infinite (SubquarterIndex S X) := not_finite_iff_infinite.mp h
  let Γ := (sourceLift W g n hs X).group
  let hG := hGraph g n hs X
  let _ := ActualOperator.finite_area_lowSpectrum_finite Γ hG
  have hTotal : sourceEnergyMeasure S X univ ≠ ⊤ := by
    rw [← WP.V5.AmbientMultiplicity.actual_lowEnergyMeasure_eq_source S A R B W hGraph g n hs X,
      actual_low_energy_total_eq_real]
    exact measure_ne_top _ _
  apply hTotal
  rw [sourceEnergyMeasure,Measure.sum_apply _ MeasurableSet.univ]
  simp_rw [Measure.dirac_apply_of_mem (mem_univ _)]
  exact ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero

include S R in
/-- The unscaled counting certificate follows from the actual finite
eigenspace catalogue on this surface. -/
theorem native_low_counting_certificate {g n : ℕ} (hs : WP.Stable g n)
    (X : G.Moduli g n (fun _ => 0)) :
    CountingCertificate ActualOperator.LowEnergy
      (ActualOperator.lowEnergyMeasure (sourceLift W g n hs X).group (hGraph g n hs X)) := by
  classical
  rw [WP.V5.AmbientMultiplicity.actual_lowEnergyMeasure_eq_source S A R B W hGraph g n hs X]
  let := source_subquarter_index_finite W hGraph S R hs X
  let := Fintype.ofFinite (SubquarterIndex S X)
  let e := (Fintype.equivFin (SubquarterIndex S X)).symm
  let : LocallyCompactSpace ActualOperator.LowEnergy := isLocallyClosed_Ico.locallyCompactSpace
  let ξ := finiteSamplePointMeasure (fun i => indexEnergy S X (e i))
  have hξ : ξ.toMeasure = sourceEnergyMeasure S X := by
    change (∑ i, Measure.dirac (indexEnergy S X (e i))) = _
    calc
      _ = ∑ j : SubquarterIndex S X, Measure.dirac (indexEnergy S X j) :=
        e.sum_comp (fun j => Measure.dirac (indexEnergy S X j))
      _ = _ := by
        apply Measure.ext
        intro U hU
        rw [Measure.finsetSum_apply,sourceEnergyMeasure,Measure.sum_apply _ hU,tsum_fintype]
  rw [← hξ]
  exact ⟨ξ.locallyFinite, ξ.regular, ξ.integerOnRelCompact⟩

set_option linter.unusedVariables false in
/-- The A_g-scaled actual positive subquarter point measure, in full
multiplicity. The source realization verifies finiteness in the readout
theorem below. The original source arguments identify that realization. -/
def nativeSourceSpectrumPointAg (W : ClassicalWPSource B)
    (hGraph : SourceGraphCertificates W) (S : SpectralGeometry H)
    (R : AmbientSpectralRealization A S) (g n : ℕ)
    (X : G.Moduli g n (fun _ => 0)) : PointMeasure ℝ≥0 := by
  classical
  exact if 1 ≤ g ∧ 2 ≤ n then
    if hFinite : Finite (SubquarterIndex S X) then
      letI : Finite (SubquarterIndex S X) := hFinite
      letI := Fintype.ofFinite (SubquarterIndex S X)
      finiteSamplePointMeasure fun i =>
        scaleEnergy (supercriticalScale P g n) (supercriticalScale_nonnegative P g n)
          (indexEnergy S X ((Fintype.equivFin (SubquarterIndex S X)).symm i))
    else emptyPointMeasure
  else emptyPointMeasure

/-- Exact readout of the original closed operator, including all repeated
indices and residual eigenvalues. -/
theorem native_source_spectrum_point_Ag_toMeasure (g n : ℕ) (hg : 1 ≤ g) (hn : 2 ≤ n)
    (hs : WP.Stable g n) (X : G.Moduli g n (fun _ => 0)) :
    (nativeSourceSpectrumPointAg W hGraph S R g n X).toMeasure =
      actualScaledMeasure (literalFamily W hGraph g n hs) P g n X := by
  classical
  have hFinite : Finite (SubquarterIndex S X) := source_subquarter_index_finite W hGraph S R hs X
  rw [nativeSourceSpectrumPointAg,ite_eq_left ⟨hg,hn⟩,dite_eq_left hFinite]
  change _ = (ActualOperator.lowEnergyMeasure (sourceLift W g n hs X).group
    (hGraph g n hs X)).map _
  rw [WP.V5.AmbientMultiplicity.actual_lowEnergyMeasure_eq_source S A R B W hGraph g n hs X]
  let f := scaleEnergy (supercriticalScale P g n) (supercriticalScale_nonnegative P g n)
  let := source_subquarter_index_finite W hGraph S R hs X
  let := Fintype.ofFinite (SubquarterIndex S X)
  have hf : Measurable f := (measurable_const.mul measurable_subtype_coe).subtype_mk
  let e := (Fintype.equivFin (SubquarterIndex S X)).symm
  change (∑ i, Measure.dirac (f (indexEnergy S X (e i)))) = (sourceEnergyMeasure S X).map f
  calc
    _ = ∑ j : SubquarterIndex S X, Measure.dirac (f (indexEnergy S X j)) :=
      e.sum_comp (fun j => Measure.dirac (f (indexEnergy S X j)))
    _ = _ := by
      apply Measure.ext
      intro U hU
      rw [Measure.finsetSum_apply,Measure.map_apply hf hU,sourceEnergyMeasure,
        Measure.sum_apply _ (hf hU),tsum_fintype]
      apply Finset.sum_congr rfl
      intro j _
      rw [Measure.dirac_apply' _ hU,Measure.dirac_apply' _ (hf hU)]
      rfl

/-- The A_g-scaled prefix includes its endpoint and uses the same
unscaled operator measure. -/
theorem native_source_spectrum_point_Ag_prefix (g n : ℕ) (hg : 1 ≤ g) (hn : 2 ≤ n)
    (hs : WP.Stable g n) (X : G.Moduli g n (fun _ => 0)) (t : ℝ≥0)
    (ha : 0 < supercriticalScale P g n) :
    (nativeSourceSpectrumPointAg W hGraph S R g n X).toMeasure (Iic t) =
      ActualOperator.lowEnergyMeasure (sourceLift W g n hs X).group (hGraph g n hs X)
        {e | e.val ≤ (t:ℝ) / supercriticalScale P g n} := by
  rw [native_source_spectrum_point_Ag_toMeasure W hGraph S R g n hg hn hs X]
  let a := supercriticalScale P g n
  let f := scaleEnergy a ha.le
  have hf : Measurable f := (measurable_const.mul measurable_subtype_coe).subtype_mk
  change ((ActualOperator.lowEnergyMeasure (sourceLift W g n hs X).group
    (hGraph g n hs X)).map f) (Iic t) = _
  rw [Measure.map_apply hf measurableSet_Iic]
  congr 1
  ext e
  change f e ≤ t ↔ _
  rw [← NNReal.coe_le_coe]
  change a * e.val ≤ (t:ℝ) ↔ e.val ≤ (t:ℝ) / a
  rw [mul_comm,le_div_iff₀ ha]

private theorem source_positive_total_measurable (g n : ℕ) :
    Measurable (fun X : G.Moduli g n (fun _ => 0) => sourceEnergyMeasure S X univ) := by
  classical
  have hEq (X : G.Moduli g n (fun _ => 0)) :
      sourceEnergyMeasure S X univ = ∑' j : ℕ,
        if ∃ e : ℝ, S.positiveEigenvalue X j = some e ∧ e < 1/4 then (1 : ℝ≥0∞) else 0 := by
    rw [sourceEnergyMeasure,Measure.sum_apply _ MeasurableSet.univ]
    simp_rw [Measure.dirac_apply_of_mem (mem_univ _)]
    let f (j : ℕ) := if ∃ e : ℝ, S.positiveEigenvalue X j = some e ∧ e < 1/4 then (1 : ℝ≥0∞) else 0
    have hf : Function.support f ⊆ {j : ℕ | ∃ e : ℝ, S.positiveEigenvalue X j = some e ∧ e < 1/4} := by
      intro j hj
      by_contra h
      change ¬∃ e : ℝ, S.positiveEigenvalue X j = some e ∧ e < 1/4 at h
      exact hj (by simp only [f,ite_eq_right h])
    calc
      _ = ∑' j : SubquarterIndex S X, f j.val := by
        apply tsum_congr
        intro j
        exact (ite_eq_left j.property).symm
      _ = _ := tsum_subtype_eq_of_support_subset hf
  simp_rw [hEq]
  exact Measurable.tsum (fun j => measurable_const.ite (S.measurable_lt g n j (1/4)) measurable_const)

theorem native_source_spectrum_point_Ag_measurable (g n : ℕ) :
    Measurable (nativeSourceSpectrumPointAg W hGraph S R g n) := by
  classical
  by_cases h : 1 ≤ g ∧ 2 ≤ n
  · let hs : WP.Stable g n := by unfold WP.Stable; omega
    let a := supercriticalScale P g n
    have ha : 0 < a := by
      unfold a supercriticalScale physicalP
      exact mul_pos (by positivity) (Real.sqrt_pos.mpr (mul_pos (pantsScale_positive g n h.1 h.2)
        (dense_parameters_positive P g n h.1 h.2).2.2.2.1))
    let ξ := nativeSourceSpectrumPointAg W hGraph S R g n
    have hread (t : ℝ≥0) (X : G.Moduli g n (fun _ => 0)) :
        (ξ X).toMeasure (Iic t) = sourceEnergyMeasure S X {e | e.val ≤ (t:ℝ)/a} := by
      rw [native_source_spectrum_point_Ag_prefix W hGraph S R g n h.1 h.2 hs X t ha,
        WP.V5.AmbientMultiplicity.actual_lowEnergyMeasure_eq_source S A R B W hGraph g n hs X]
    have hm (t : ℝ≥0) : Measurable (fun X => (ξ X).toMeasure (Iic t)) := by
      simp_rw [hread t]
      by_cases ht : (t:ℝ)/a < 1/4
      · exact source_prefix_measurable S g n _ ht
      · have he : {e : ActualOperator.LowEnergy | e.val ≤ (t:ℝ)/a} = univ :=
          Set.eq_univ_of_forall (fun e => e.property.2.le.trans (le_of_not_gt ht))
        simp_rw [he]
        exact source_positive_total_measurable S g n
    have hCount (t : ℝ≥0) : Measurable (fun X => (ξ X).count ℝ≥0 (nnrealPrefixWindow t)) := by
      apply measurable_to_countable
      intro Y
      have hSet :
          (fun X => (ξ X).count ℝ≥0 (nnrealPrefixWindow t)) ⁻¹'
              {(ξ Y).count ℝ≥0 (nnrealPrefixWindow t)} =
            {X | (ξ X).toMeasure (Iic t) = (ξ Y).toMeasure (Iic t)} := by
        ext Z
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq]
        change _ ↔ (ξ Z).toMeasure (nnrealPrefixWindow t).carrier =
          (ξ Y).toMeasure (nnrealPrefixWindow t).carrier
        rw [(ξ Z).count_spec ℝ≥0 (nnrealPrefixWindow t),
          (ξ Y).count_spec ℝ≥0 (nnrealPrefixWindow t), Nat.cast_inj]
      rw [hSet]
      exact measurableSet_eq_fun (hm t) measurable_const
    have hMeasure := CountReconstruction.nnreal_toMeasure_measurable_of_prefix_counts ξ hCount
    let _ : SecondCountableTopology (PointMeasure ℝ≥0) :=
      (pointMeasure_vague_metrizable_secondCountable ℝ≥0).2
    apply CountReconstruction.pointMeasure_measurable_of_integrals
    intro f
    let K : ProbabilityTheory.Kernel (G.Moduli g n (fun _ => 0)) ℝ≥0 :=
      ⟨fun X => (ξ X).toMeasure,hMeasure⟩
    exact (f.continuous.measurable.stronglyMeasurable.integral_kernel (κ := K)).measurable
  · have he : nativeSourceSpectrumPointAg W hGraph S R g n =
        fun _ => (emptyPointMeasure : PointMeasure ℝ≥0) := by
      funext X
      exact ite_eq_right h
    rw [he]
    exact measurable_const

/-- The constructed family agrees with the previous packaging of exactly
the same point measure whenever the larger regularity bundle is given. -/
theorem native_source_spectrum_point_Ag_eq (Reg : SpectralClassicalRegularity W hGraph)
    (g n : ℕ) (X : G.Moduli g n (fun _ => 0)) :
    nativeSourceSpectrumPointAg W hGraph S R g n X =
      sourceDenseSpectrumPointAg W hGraph Reg g n X := by
  classical
  by_cases h : 1 ≤ g ∧ 2 ≤ n
  · let hs : WP.Stable g n := by unfold WP.Stable; omega
    apply pointMeasure_ext_toMeasure
    rw [native_source_spectrum_point_Ag_toMeasure W hGraph S R g n h.1 h.2 hs X,
      sourceDenseSpectrumPointAg_eq_source W hGraph Reg g n h.1 h.2 X hs]
    rfl
  · apply pointMeasure_ext_toMeasure
    rw [nativeSourceSpectrumPointAg,ite_eq_right h,sourceDenseSpectrumPointAg,
      sourceDenseSpectrumPoint,dite_eq_right h,pointMeasureDilation_toMeasure]
    simp [emptyPointMeasure]

end WP.V5.Stage1.SupercriticalActualRates
