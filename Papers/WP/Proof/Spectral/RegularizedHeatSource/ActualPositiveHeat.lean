import Papers.WP.Proof.Spectral.ActualLowEnergyTailMean.Complete
import Papers.WP.Proof.Spectral.RegularizedHeatSource.PositiveHeatPrefix
import Papers.WP.Proof.Spectral.CriticalMatching.ActualTruncatedCount
import Mathlib.MeasureTheory.Measure.GiryMonad

/-! Expected heat mass of the positive discrete spectrum near zero in (V.15). -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v w a
namespace WP.V5.Stage1.RegularizedHeat

open Set MeasureTheory WP WP.External
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Spectral WP.V5.AmbientSpectral WP.Task2.CoefficientsWindows
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Wrappers
open scoped _root_.Topology ENNReal NNReal MatrixGroups UpperHalfPlane

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G}
  (Top : MulticurveTopology.{u,v,w,a} G H) (A : AmbientRealization H)
  (AC : AmbientCurveCompatibility A Top) (B : SourceBundle A AC.complete_domain)
  (W : ClassicalWPSource B) (hGraph : SourceGraphCertificates W) (S : SpectralGeometry H)
  (RH : AmbientSpectralRealization A S) (MI : MirzakhaniIntegration G H Top)
  (Slices : ClassicalBorderedSlices W) (M : HuangBorderedModuliFamily.{u,v,w} G)
  (N : NativeBorderedFamilySource Slices M)

include S RH MI Slices M N

/-- The literal positive low-energy WP mean heat contribution has order
`n / sqrt(t)` on every bounded genus/cusp-ratio window. The count and
the heat statistic use the same graph and source lift. -/
theorem actual_wp_positive_low_heat_bound :
    ∃ v₀ ∈ Ioc (0 : ℝ) (1/8), ∀ α : ℝ, 0 < α → ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ,
      ∀ (g n : ℕ) (hs : Stable g n), (g : ℝ) ≤ α*(n : ℝ) → n₀ ≤ n →
        ∀ t : ℝ, 0 < t →
          Measurable (fun X : G.Moduli g n (fun _ => 0) =>
            ∫⁻ e in {e | e.val ≤ v₀}, ENNReal.ofReal (Real.exp (-t*e.val))
              ∂ActualOperator.lowEnergyMeasure (sourceLift W g n hs X).group (hGraph g n hs X)) ∧
          (∫⁻ X : G.Moduli g n (fun _ => 0),
            ∫⁻ e in {e | e.val ≤ v₀}, ENNReal.ofReal (Real.exp (-t*e.val))
              ∂ActualOperator.lowEnergyMeasure (sourceLift W g n hs X).group (hGraph g n hs X)
            ∂wpProbability G g n) ≤ ENNReal.ofReal (C*(n : ℝ)/Real.sqrt t) := by
  obtain ⟨v,hv,_,hLow⟩ :=
    ActualLowMean.actual_uniform_low_energy_tail Top A AC B W hGraph S RH MI Slices M N
  let v₀ := min v (1/8)
  have h0 : 0 < v₀ := lt_min hv (by norm_num)
  let D := ∑' j : ℕ, (2*Real.exp (-1))^j
  have hD : 0 < D := by
    have hq : 2*Real.exp (-1) < 1 := by
      have h : (2:ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (show (1:ℝ) ≠ 0 by norm_num)]
      rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos _), one_mul]
      exact h
    have hsum : Summable (fun j : ℕ => (2*Real.exp (-1))^j) :=
      summable_geometric_of_abs_lt_one (by
        rw [abs_of_pos (by positivity : 0 < 2*Real.exp (-1))]
        exact hq)
    refine zero_lt_one.trans_le ?_
    simpa only [pow_zero] using hsum.le_tsum 0 (fun j _ => by positivity)
  refine ⟨v₀, ⟨h0,min_le_right _ _⟩, fun α hα => ?_⟩
  obtain ⟨C,hC,n₀,hCount⟩ := hLow α hα
  refine ⟨C*D,mul_pos hC hD,n₀,fun g n hs hRatio hn t ht => ?_⟩
  let Ω := G.Moduli g n (fun _=>0)
  let μ (X : Ω) := ActualOperator.lowEnergyMeasure
    (sourceLift W g n hs X).group (hGraph g n hs X)
  let cutoff : Set ActualOperator.LowEnergy := {e | e.val ≤ v₀}
  let energy (e : ActualOperator.LowEnergy) : ℝ≥0 := ⟨e.val,e.property.1⟩
  have hmE : Measurable energy := measurable_subtype_coe.subtype_mk
  have hmC : MeasurableSet cutoff := measurableSet_le measurable_subtype_coe measurable_const
  let ν (X : Ω) : Measure ℝ≥0 := ((μ X).restrict cutoff).map energy
  have hEval (x : ℝ≥0) (X : Ω) :
      ν X (Iic x) = μ X {e | e.val ≤ min (x:ℝ) v₀} := by
    rw [show ν X = ((μ X).restrict cutoff).map energy from rfl,
      Measure.map_apply hmE measurableSet_Iic,
      Measure.restrict_apply (hmE measurableSet_Iic)]
    congr 1
    ext e
    change (e.val ≤ (x:ℝ) ∧ e.val ≤ v₀) ↔ e.val ≤ min (x:ℝ) v₀
    exact le_min_iff.symm
  have hzero (X : Ω) : μ X {e | e.val ≤ 0} = 0 := by
    let zeroEnergy : ActualOperator.LowEnergy := ⟨0,⟨le_rfl,by norm_num⟩⟩
    rw [show {e : ActualOperator.LowEnergy | e.val ≤ 0} = {zeroEnergy} by
      ext e
      change e.val ≤ 0 ↔ e = zeroEnergy
      constructor
      · intro h
        exact Subtype.ext (le_antisymm h e.property.1)
      · rintro rfl
        exact le_rfl]
    simpa [μ,zeroEnergy] using
      CriticalActualGap.lowEnergyMeasure_singleton
        (sourceLift W g n hs X).group (hGraph g n hs X) zeroEnergy
  have hZeroPrefix (X : Ω) : ν X (Iic (0:ℝ≥0)) = 0 := by
    rw [hEval, NNReal.coe_zero, min_eq_left h0.le, hzero]
  have hPositive (x : ℝ≥0) (hx : x ≠ 0) :
      0 < min (x:ℝ) v₀ := lt_min (by exact_mod_cast (pos_iff_ne_zero.mpr hx)) h0
  have hSmall (x : ℝ≥0) : min (x:ℝ) v₀ ≤ v :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hTotal (X : Ω) : ν X univ = μ X cutoff := by
    rw [show ν X = ((μ X).restrict cutoff).map energy from rfl,
      Measure.map_apply hmE MeasurableSet.univ, preimage_univ, Measure.restrict_apply_univ]
  let (X : Ω) : IsFiniteMeasure (ν X) := by
    constructor
    rw [hTotal]
    change ActualOperator.lowEnergyMeasure (sourceLift W g n hs X).group (hGraph g n hs X)
      {e | e.val ≤ v₀} < ⊤
    rw [CriticalMatching.actualLowMeasure_window_eq_finrank]
    exact ENNReal.natCast_lt_top _
  have hmν : Measurable ν := by
    apply Measurable.measure_of_isPiSystem (μ := ν) ((BorelSpace.measurable_eq (α := ℝ≥0)).trans (borel_eq_generateFrom_Iic ℝ≥0)) isPiSystem_Iic
    · rintro _ ⟨x,rfl⟩
      by_cases hx : x = 0
      · subst x
        simpa only [hZeroPrefix] using (measurable_const : Measurable (fun _ : Ω => (0:ℝ≥0∞)))
      · simpa only [hEval] using (hCount g n hs hRatio hn (min (x:ℝ) v₀) (hPositive x hx) (hSmall x)).1
    · simpa only [hTotal] using (hCount g n hs hRatio hn v₀ h0 (min_le_left _ _)).1
  let η := (wpProbability G g n).bind ν
  have hprefix (x : ℝ≥0) :
       η (Iic x) ≤ ENNReal.ofReal ((C*(n:ℝ))*Real.sqrt (x:ℝ)) := by
    rw [show η = (wpProbability G g n).bind ν from rfl,
      Measure.bind_apply measurableSet_Iic hmν.aemeasurable]
    by_cases hx : x = 0
    · subst x
      simp only [hZeroPrefix, lintegral_zero]
      exact zero_le
    · simp only [hEval]
      exact (hCount g n hs hRatio hn _ (hPositive x hx) (hSmall x)).2.2.2.trans
        (ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (min_le_left _ _)) (by positivity)))
  let f (x : ℝ≥0) := ENNReal.ofReal (Real.exp (-t*(x:ℝ)))
  have hmf : Measurable f :=
    ((measurable_const.mul measurable_subtype_coe).exp).ennreal_ofReal
  have hEq (X : Ω) :
      (∫⁻ x, f x ∂ν X) =
        ∫⁻ e in {e | e.val ≤ v₀}, ENNReal.ofReal (Real.exp (-t*e.val)) ∂μ X := by
    exact lintegral_map hmf hmE
  let heat (X : Ω) := ∫⁻ e in cutoff, ENNReal.ofReal (Real.exp (-t*e.val)) ∂μ X
  change Measurable heat ∧ (∫⁻ X, heat X ∂wpProbability G g n) ≤ _
  rw [show heat = fun X => ∫⁻ x, f x ∂ν X from funext (fun X => (hEq X).symm)]
  constructor
  · exact Measure.measurable_lintegral hmf |>.comp hmν
  · rw [← Measure.lintegral_bind hmν.aemeasurable hmf.aemeasurable]
    have h := positive_heat_bound_of_sqrt_prefix η (C*(n:ℝ)) (by positivity) hprefix t ht
    change (∫⁻ x, f x ∂η) ≤ ENNReal.ofReal ((C*(n:ℝ)/Real.sqrt t)*D) at h
    rw [show (C*(n:ℝ)/Real.sqrt t)*D = C*D*(n:ℝ)/Real.sqrt t by ring] at h
    exact h

end WP.V5.Stage1.RegularizedHeat
