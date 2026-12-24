import Papers.WP.Proof.Spectral.RegularizedHeatSource.OriginalAbelCompactSpectralPairing
import Papers.WP.Proof.Spectral.RegularizedHeatSource.PositiveSpectralRowNorms

/-! The actual positive Abel quadratic pairing is the sum of the square
norms of its fixed original point and Eisenstein coefficient rows. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory
open scoped MatrixGroups UpperHalfPlane ComplexConjugate ENNReal Topology InnerProductSpace

namespace WP.V5.Stage1.RegularizedHeat

open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving WP.V5.Local WP.V5.Local.Representation
open WP.V5.AmbientSpectral WP.V5.Spectral.DetectorProof
open WP.V5.Stage1.RegularizedHeat.SourceProposal WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm
open ActualOperator PartialSpectral

variable (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ))
  [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
  (hG : GraphSingleValued (closedDifferentialGraph l.group))
  (C : Cusps.CuspAtlas l.group)

local notation "D" => l.group
local notation "Q" => ActualPDE.Surface D
local notation "V" => ActualPDE.L2Space D
local notation "μ" => ActualPDE.surfaceArea D

local instance pointModeMeasurableSpace : MeasurableSpace (OriginalPointMode D hG) := ⊤

local instance pointModeMeasurableSingletonClass : MeasurableSingletonClass (OriginalPointMode D hG) :=
  ⟨fun _ => trivial⟩

/-- The original positive point coefficient of a literal physical input. -/
def originalAbelPointRow [IsFiniteMeasure (ActualPDE.surfaceArea l.group)] (q : ℝ→ℝ) (u : V)
    (z : OriginalPointMode D hG) : ℂ :=
  (Real.sqrt (q z.1.val):ℂ)*⟪originalPointModeVector D hG z,u⟫_ℂ

/-- The normalized critical coefficient of a literal physical input. -/
def originalAbelContinuousRow (E : Fin C.count→ℂ→Q→ℂ) (q : ℝ→ℝ) (g : Q→ℂ)
    (p : ℝ×Fin C.count) : ℂ :=
  (Real.sqrt (q (criticalSpectralEnergy p.1)/(4*Real.pi)):ℂ)*
    ∫ y,conj (g y)*E p.2 ((1/2:ℂ)+(p.1:ℂ)*Complex.I) y ∂μ

include hG in
private theorem original_compact_one_eisenstein_coefficient_continuous
    (E : Fin C.count→ℂ→Q→ℂ) (hE : EisensteinIdentification D C E)
    (hArea : μ univ≠⊤) (g : Q→ℂ) (hg : MemLp g 2 μ) (hgc : HasCompactSupport g)
    (i : Fin C.count) :
    Continuous (fun r : ℝ => ∫ y,conj (g y)*E i ((1/2:ℂ)+(r:ℂ)*Complex.I) y ∂μ) := by
  obtain ⟨T₀,_,hT₀,_,hCut⟩ := exists_compact_source_cusp_cutoff D C g hgc
  let T := T₀+1
  let Y := max (T+1) (1/(2*Real.sinh (1/4)))+1
  have hT : T₀<T := lt_add_one _
  have hYT : T+1≤Y := (le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)
  have hY : 0<Y := by dsimp only [T] at hYT; linarith
  have hD : 1/(2*Real.sinh (1/4))<Y := (le_max_right _ _).trans_lt (lt_add_one _)
  have hT' (j : Fin C.count) : C.height j<T := (hT₀ j).trans_lt hT
  have hCut' (j : Fin C.count) (s : ℂ) (y : Q) :
      conj (g y)*originalIncomingCuspWave D C j s T y=0 := by
    rcases hCut T hT j y with h | h
    · simp [h]
    · rw [h s,mul_zero]
  let S (r : ℝ) := (1/2:ℂ)+(r:ℂ)*Complex.I
  have hS : Continuous S := continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hRe (r : ℝ) : (S r).re=1/2 := by norm_num [S,Complex.add_re,Complex.mul_re]
  apply continuous_iff_continuousAt.mpr
  intro r
  exact ((actual_eisenstein_compact_pairing_analyticAt_critical D C hG hArea E hE i
    hT' hYT hY hD g hg hCut' (S r) (hRe r)).1.continuousAt).comp hS.continuousAt

variable [hFinite : IsFiniteMeasure (ActualPDE.surfaceArea l.group)]
include hFinite

/-- Exact L² spectral rows of a positive compact Abel test on the literal
original covered surface, with the continuous factor `1/(4π)`. -/
theorem original_abel_weighted_spectral_rows
    (E : Fin C.count→ℂ→Q→ℂ) (hE : EisensteinIdentification D C E)
    (f : ℝ→ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hfc : HasCompactSupport f)
    (hEven : Function.Even f) {T : ℝ} (hT : 0≤T) (hfT : ∀ x>T, f x=0)
    (q : ℝ→ℝ) (hq : Measurable q) (M : ℝ) (hM : ∀ x, 0≤q x ∧ q x≤M)
    (hqf : ∀ x≥0, q x=originalAbelEnergyMultiplier f x)
    (g : Q→ℂ) (hg : ActualPDE.IsSmoothSquareIntegrable D g) (hgc : HasCompactSupport g) :
    let a := originalAbelPointRow Γ l hG q (hg.2.toLp g)
    let b := originalAbelContinuousRow Γ l C E q g
    let ν := (volume : Measure ℝ).prod (Measure.count : Measure (Fin C.count))
    ∃ (ha : MemLp a 2 Measure.count) (hb : MemLp b 2 ν),
      ‖ha.toLp a‖^2+‖hb.toLp b‖^2 =
        (∫ x : Q, inner ℂ (g x) (∫ y : Q, (orbitAbelKernel D f x y:ℂ)*g y ∂μ) ∂μ).re := by
  intro a b ν
  let _ : Countable (OriginalPointMode D hG) := original_point_mode_countable D hG
  have hQ (x : ℝ) : ‖q x‖≤M := by rw [Real.norm_of_nonneg (hM x).1]; exact (hM x).2
  obtain ⟨hMass,hPair⟩ := original_compact_abel_spectral_pairing Γ l hG C E hE f hf hfc hEven
    hT hfT q hq M hQ hqf g hg hgc
  let v := hg.2.toLp g
  let A (z : OriginalPointMode D hG) := ⟪originalPointModeVector D hG z,v⟫_ℂ
  let P (r : ℝ) := originalCompactEisensteinParameterMass D C E g r/(4*Real.pi)
  let m := (volume : Measure ℝ).withDensity (fun r => ENNReal.ofReal (P r))
  let n := Measure.sum (fun z : OriginalPointMode D hG =>
    ENNReal.ofReal (‖A z‖^2) • Measure.dirac z.1.val)
  change IsFiniteMeasure (Measure.map criticalSpectralEnergy m+n) at hMass
  let _ : IsFiniteMeasure (Measure.map criticalSpectralEnergy m+n) := hMass
  have haFin : (∑' z, ENNReal.ofReal (‖A z‖^2))<⊤ := by
    have hn := (Measure.le_add_left (le_refl n) : n≤Measure.map criticalSpectralEnergy m+n)
    have hN := (hn univ).trans_lt (measure_lt_top _ univ)
    simpa [n,Measure.sum_apply _ MeasurableSet.univ] using hN
  obtain ⟨ha,hReadA⟩ := positive_weighted_count_row A (fun z => q z.1.val) M (fun z => hM z.1.val) haFin
  have hEne : Measurable criticalSpectralEnergy :=
    (continuous_const.add (continuous_id.pow 2) : Continuous (fun r : ℝ => 1/4+r^2)).measurable
  have hSel (r : ℝ) : 0≤P r :=
    div_nonneg (Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _) (by positivity)
  have hPm : Measurable P :=
    ((original_compact_Eisenstein_parameter_mass_regular D C hG (measure_ne_top _ _) E hE g hg hgc).1.div_const _).measurable
  have hmFin : IsFiniteMeasure m := by
    constructor
    have hle : Measure.map criticalSpectralEnergy m≤Measure.map criticalSpectralEnergy m+n :=
      Measure.le_add_right (le_refl _)
    have he := (hle univ).trans_lt (measure_lt_top _ univ)
    simpa only [Measure.map_apply hEne MeasurableSet.univ,preimage_univ] using he
  let _ : IsFiniteMeasure m := hmFin
  have hIntQ : Integrable (fun r => q (criticalSpectralEnergy r)) m :=
    (integrable_const M).mono' (hq.comp hEne).aestronglyMeasurable (ae_of_all _ fun r => hQ _)
  have hIntP : Integrable (fun r => q (criticalSpectralEnergy r)*P r) := by
    have hi := (integrable_withDensity_iff_integrable_smul' hPm.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)).1 hIntQ
    simpa only [ENNReal.toReal_ofReal (hSel _),smul_eq_mul,mul_comm] using hi
  have hbM (i : Fin C.count) : Measurable (fun r => b (r,i)) :=
    (Complex.continuous_ofReal.measurable.comp (Real.continuous_sqrt.measurable.comp
      ((hq.comp hEne).div_const _))).mul
      (original_compact_one_eisenstein_coefficient_continuous Γ l hG C E hE (measure_ne_top _ _) g hg.2 hgc i).measurable
  have hbRead (r : ℝ) : (∑ i, ‖b (r,i)‖^2)=q (criticalSpectralEnergy r)*P r := by
    have hsq : (Real.sqrt (q (criticalSpectralEnergy r)/(4*Real.pi)))^2 =
      q (criticalSpectralEnergy r)/(4*Real.pi) := Real.sq_sqrt (div_nonneg (hM _).1 (by positivity))
    simp only [b,originalAbelContinuousRow,norm_mul,mul_pow,Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _),hsq,←Complex.normSq_eq_norm_sq,←Finset.mul_sum]
    dsimp only [P,originalCompactEisensteinParameterMass]
    ring
  have hbI : Integrable (fun r => ∑ i, ‖b (r,i)‖^2) :=
    hIntP.congr (ae_of_all _ fun r => (hbRead r).symm)
  obtain ⟨hb,hReadB⟩ := positive_finite_cusp_product_row (fun r i => b (r,i)) hbM hbI
  change ‖ha.toLp a‖^2=∑' z : OriginalPointMode D hG,q z.1.val*‖A z‖^2 at hReadA
  change ‖hb.toLp b‖^2=∫ r : ℝ,∑ j,‖b (r,j)‖^2 at hReadB
  refine ⟨ha,hb,?_⟩
  rw [hReadA,hReadB,hPair]
  congr 1
  simp_rw [hbRead]
  rw [←integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ fun r => by dsimp [P]; ring

end WP.V5.Stage1.RegularizedHeat
