import Papers.WP.Proof.Spectral.RegularizedHeatSource.OriginalAbelLocalSpectralDiagonal
import Papers.WP.Proof.Spectral.RegularizedHeatSource.PositiveDiagonalFubini

/-! The original positive local pretrace integrates on the actual
physical compact truncation, with both literal spectral sides. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000

open Set Filter MeasureTheory
open scoped MatrixGroups UpperHalfPlane ENNReal Topology ComplexConjugate

namespace WP.V5.Stage1.RegularizedHeat

open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving
open WP.V5.Local WP.V5.Local.Representation WP.V5.AmbientSpectral
open WP.V5.Spectral.DetectorProof
open WP.V5.Stage1.RegularizedHeat.SourceProposal WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm
open ActualOperator PartialSpectral

variable (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ))
  [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
  (hG : GraphSingleValued (closedDifferentialGraph l.group))
  (C : Cusps.CuspAtlas l.group)

local notation "D" => l.group
local notation "Q" => ActualPDE.Surface D
local notation "μ" => ActualPDE.surfaceArea D
local instance originalTracePointModeSpace : MeasurableSpace (OriginalPointMode D hG) := ⊤
local instance originalTracePointModeMeasurableSingleton : MeasurableSingletonClass (OriginalPointMode D hG) :=
  ⟨fun _ => trivial⟩

variable [hFinite : IsFiniteMeasure (ActualPDE.surfaceArea l.group)]
include hFinite

/-- Exact spectral truncation of the original continuous positive Abel
kernel, before performing the physical Maaß–Selberg subtraction. -/
theorem original_positive_abel_truncated_spectral_trace
    (E : Fin C.count→ℂ→Q→ℂ) (hE : EisensteinIdentification D C E)
    (f : ℝ→ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hfc : HasCompactSupport f)
    (hEven : Function.Even f) {T : ℝ} (hT : 0≤T) (hfT : ∀ x>T, f x=0)
    (q : ℝ→ℝ) (hq : Measurable q) (M : ℝ) (hM : ∀ x,0≤q x ∧ q x≤M)
    (hqf : ∀ x≥0, q x=originalAbelEnergyMultiplier f x)
    (K : Set Q) (hK : IsCompact K) :
    Integrable (fun r : ℝ => q (criticalSpectralEnergy r)*
      ∑ i,∫ x in K,‖E i ((1/2:ℂ)+(r:ℂ)*Complex.I) x‖^2 ∂μ) ∧
    (∫ x in K,orbitAbelKernel D f x x ∂μ) =
      (∑' z : OriginalPointMode D hG, q z.1.val*
        (∫ x in K, ‖originalPointModeFunction Γ l hG z x‖^2 ∂μ))+
      (1/(4*Real.pi))*∫ r : ℝ,q (criticalSpectralEnergy r)*
        ∑ i, ∫ x in K, ‖E i ((1/2:ℂ)+(r:ℂ)*Complex.I) x‖^2 ∂μ := by
  let _ : Countable (OriginalPointMode D hG) := original_point_mode_countable D hG
  let pointMode := originalPointModeFunction Γ l hG
  let ν := (volume : Measure ℝ).prod (Measure.count : Measure (Fin C.count))
  let U := Measure.restrict μ K
  let s (r : ℝ) := (1/2:ℂ)+(r:ℂ)*Complex.I
  let A (x : Q) (z : OriginalPointMode D hG) := q z.1.val*‖pointMode z x‖^2
  let B (x : Q) (w : ℝ×Fin C.count) := q (criticalSpectralEnergy w.1)/(4*Real.pi)*‖E w.2 (s w.1) x‖^2
  have hEne : Measurable criticalSpectralEnergy :=
    (continuous_const.add (continuous_id.pow 2) : Continuous (fun r : ℝ => 1/4+r^2)).measurable
  have hP (z : OriginalPointMode D hG) : Continuous (pointMode z) :=
    ((exists_original_point_mode_representative D hG z).choose_spec.choose_spec).1
  have hAm : Measurable (Function.uncurry A) := by
    apply measurable_from_prod_countable_left
    intro z
    change Measurable (fun x : Q => q z.1.val*‖pointMode z x‖^2)
    exact ((hP z).norm.pow 2).measurable.const_mul _
  have hBm : Measurable (Function.uncurry B) := by
    let J (p : (Q×ℝ)×Fin C.count) := B p.1.1 (p.1.2,p.2)
    have hJ : Measurable J := by
      apply measurable_from_prod_countable_left
      intro i
      have he := (original_critical_eisenstein_joint_measurable D C hG (measure_ne_top _ _) E hE i).comp
        (measurable_snd.prodMk measurable_fst : Measurable (fun p : Q×ℝ => (p.2,p.1)))
      exact (((hq.comp hEne).comp measurable_snd).div_const _).mul (he.norm.pow_const 2)
    exact hJ.comp (by fun_prop : Measurable fun p : Q×(ℝ×Fin C.count) => ((p.1,p.2.1),p.2.2))
  have hA₀ (x z) : 0≤A x z := mul_nonneg (hM _).1 (sq_nonneg _)
  have hB₀ (x w) : 0≤B x w := mul_nonneg (div_nonneg (hM _).1 (by positivity)) (sq_nonneg _)
  have hRows (x : Q) : Integrable (A x) Measure.count ∧ Integrable (B x) ν ∧
      (∫ z,A x z ∂Measure.count)+(∫ w,B x w ∂ν)=orbitAbelKernel D f x x := by
    obtain ⟨ha,hb,hd⟩ := original_positive_abel_local_pretrace Γ l hG C E hE f hf hfc hEven
      hT hfT q hq M hM hqf x
    have hA (z : OriginalPointMode D hG) :
        ‖(Real.sqrt (q z.1.val):ℂ)*conj (pointMode z x)‖^2=A x z := by
      simp only [norm_mul,mul_pow,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Complex.norm_conj,Real.sq_sqrt (hM _).1,A]
    have hB (w : ℝ×Fin C.count) :
        ‖(Real.sqrt (q (criticalSpectralEnergy w.1)/(4*Real.pi)):ℂ)*E w.2 (s w.1) x‖^2=B x w := by
      have hN : 0≤q (criticalSpectralEnergy w.1)/(4*Real.pi) := div_nonneg (hM _).1 (by positivity)
      simp only [norm_mul,mul_pow,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt hN,B]
    have haI := (memLp_two_iff_integrable_sq_norm (MemLp.aestronglyMeasurable ha)).mp ha
    have hbI := (memLp_two_iff_integrable_sq_norm (MemLp.aestronglyMeasurable hb)).mp hb
    refine ⟨haI.congr (ae_of_all _ hA),hbI.congr (ae_of_all _ hB),?_⟩
    have heA : (∫ z,A x z ∂Measure.count)=
        ∫ z : OriginalPointMode D hG,‖(Real.sqrt (q z.1.val):ℂ)*conj (pointMode z x)‖^2 ∂Measure.count :=
      integral_congr_ae (ae_of_all _ fun z => (hA z).symm)
    have heB : (∫ w,B x w ∂ν)=
        ∫ w : ℝ×Fin C.count,‖(Real.sqrt (q (criticalSpectralEnergy w.1)/(4*Real.pi)):ℂ)*E w.2 (s w.1) x‖^2 ∂ν :=
      integral_congr_ae (ae_of_all _ fun w => (hB w).symm)
    rw [heA,heB]
    exact hd
  have hGeo := continuous_orbitAbelKernel D f hf hEven T hT hfT
  have hI : Integrable (fun x => orbitAbelKernel D f x x) U :=
    (hGeo.comp (continuous_id.prodMk continuous_id)).continuousOn.integrableOn_compact hK
  obtain ⟨hAF,hBF,hF⟩ := positive_two_diagonal_integral_swap U Measure.count ν A B
    (fun x => orbitAbelKernel D f x x) hAm hBm hA₀ hB₀
    (fun x => (hRows x).1) (fun x => (hRows x).2.1) hI (fun x => (hRows x).2.2)
  have hContinuousRow : Integrable (fun r : ℝ => q (criticalSpectralEnergy r)*
      ∑ i,∫ x in K,‖E i (s r) x‖^2 ∂μ) := by
    have hJ : Integrable (fun w => ∫ x,B x w ∂U) ν := by
      simpa only [Function.uncurry_apply_pair] using hBF.integral_prod_right
    have hJ' : Integrable (fun r => ∫ i,∫ x,B x (r,i) ∂U ∂Measure.count) :=
      hJ.integral_prod_left
    have hEq (r : ℝ) : (∫ i,∫ x,B x (r,i) ∂U ∂Measure.count) =
        (q (criticalSpectralEnergy r)/(4*Real.pi))*(∑ i,∫ x,‖E i (s r) x‖^2 ∂U) := by
      simp_rw [B,integral_const_mul,integral_count]
    apply (hJ'.const_mul (4*Real.pi)).congr
    exact ae_of_all _ fun r => by
      change (4*Real.pi)*(∫ i,∫ x,B x (r,i) ∂U ∂Measure.count)=
        q (criticalSpectralEnergy r)*(∑ i,∫ x,‖E i (s r) x‖^2 ∂U)
      rw [hEq]
      field_simp [Real.pi_ne_zero]
  refine ⟨hContinuousRow,?_⟩
  rw [hF]
  have hPoint : (∫ z,∫ x,A x z ∂U ∂Measure.count)=
      ∑' z : OriginalPointMode D hG, q z.1.val*(∫ x,‖pointMode z x‖^2 ∂U) := by
    have hJ : Integrable (fun z => ∫ x,A x z ∂U) Measure.count := by
      simpa only [Function.uncurry_apply_pair] using hAF.integral_prod_right
    rw [integral_countable hJ]
    simp only [measureReal_def,Measure.count_singleton,ENNReal.toReal_one,one_smul]
    simp_rw [A,integral_const_mul]
  have hCont : (∫ w,∫ x,B x w ∂U ∂ν)=
      (1/(4*Real.pi))*∫ r : ℝ,q (criticalSpectralEnergy r)*∑ i,∫ x,‖E i (s r) x‖^2 ∂U := by
    have hJ : Integrable (fun w => ∫ x,B x w ∂U) ν := by
      simpa only [Function.uncurry_apply_pair] using hBF.integral_prod_right
    rw [show ν=(volume : Measure ℝ).prod (Measure.count : Measure (Fin C.count)) from rfl,
      integral_prod _ hJ]
    simp only [integral_count]
    rw [←integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all _ fun r => by
      simp_rw [B,integral_const_mul,←Finset.mul_sum]
      ring
  exact congrArg₂ (·+·) hPoint hCont

end WP.V5.Stage1.RegularizedHeat
