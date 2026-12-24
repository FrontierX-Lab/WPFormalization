import Papers.WP.Proof.Spectral.EisensteinConstantTerm.OriginalScatteringReality
import Papers.WP.Proof.Spectral.EisensteinConstantTerm.OutgoingModeIndependence

/-! Deep angular coefficients identify the original scattering entries in the initial domain. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Filter MeasureTheory Set
open scoped Topology ContDiff MatrixGroups UpperHalfPlane ENNReal BigOperators

namespace WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm

open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving WP.V5.Stage1.FermiCollar
open WP.V5.Stage1.RegularizedHeat.SourceProposal WP.V5.Stage1.DenseCuspZero
open ActualOperator PartialSpectral

variable (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  (C : Cusps.CuspAtlas Γ)

local notation "Q" => ActualPDE.Surface Γ

/-- Any actual initial two-wave decomposition with zero angular mean remainder has the exact
original width-one outgoing scattering coefficient. -/
theorem original_initial_scattering_eq_outgoing_of_zero_means_of_initial
    {E : Fin C.count → ℂ → Q → ℂ} (hE : InitialEisensteinIdentification Γ C E)
    (i j : Fin C.count) (s : ℂ) (hs : 1 < s.re)
    {T Y : ℝ} (hT : ∀ i, C.height i < T) (hYT : T + 1 ≤ Y) (hY : 0 < Y)
    (β : Fin C.count → ℂ) (u : Q → ℂ) (hu : Continuous u)
    (hZero : HasZeroTailMeans C Y⁻¹ u)
    (hPoint : ∀ p : Q, E j s p = u p + originalIncomingCuspWave Γ C j s T p +
      ∑ l, β l * originalIncomingCuspWave Γ C l (1 - s) T p) :
    scatteringMatrix Γ C E s i j = β i := by
  have hNonzero : (volume : Measure ℝ).restrict (Ici Y) ≠ 0 := by
    intro hz
    have h := congrArg (fun μ : Measure ℝ => μ (Icc Y (Y + 1))) hz
    rw [Measure.restrict_apply measurableSet_Icc, inter_eq_left.mpr (fun y hy => hy.1),
      Real.volume_Icc, Measure.coe_zero, Pi.zero_apply, show Y + 1 - Y = 1 by ring,
      ENNReal.ofReal_one] at h
    exact one_ne_zero h
  have : NeBot (ae ((volume : Measure ℝ).restrict (Ici Y))) := ae_neBot.mpr hNonzero
  have hMean := hZero i
  rw [inv_inv] at hMean
  obtain ⟨y, hy, hMeanY⟩ := ((ae_restrict_mem (μ := volume) measurableSet_Ici).and hMean).exists
  have hy₀ : 0 < y := hY.trans_le hy
  let y₀ : {y : ℝ // 0 < y} := ⟨y, hy₀⟩
  let p (t : ℝ) := Cusps.horocyclePoint Γ (C.scaling i) t y₀
  have hp : Continuous p := by
    apply (OrbitSurface.continuous_projection Γ).comp
    apply (isometry_smul ℍ (C.scaling i)).continuous.comp
    apply UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr
    change Continuous (fun t : ℝ => (t : ℂ) + (y : ℂ) * Complex.I)
    exact Complex.continuous_ofReal.add continuous_const
  let m (l : Fin C.count) (w : ℂ) (t : ℝ) := originalIncomingCuspWave Γ C l w T (p t)
  have hm (l : Fin C.count) (w : ℂ) : Continuous (m l w) :=
    (continuous_of_zeroExtendedLift_continuousOn Γ
      (original_incoming_cusp_wave_smooth Γ C l w (hT l)).continuousOn).comp hp
  let v : Q → ℂ := ∑ l, β l • originalIncomingCuspWave Γ C l (1 - s) T
  let outgoing (t : ℝ) := v (p t)
  have hOut (t : ℝ) : outgoing t = ∑ l, β l * m l (1 - s) t := by
    simp only [outgoing, v, m, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hOutC : Continuous outgoing := by
    rw [show outgoing = (fun t => ∑ l, β l * m l (1 - s) t) from funext hOut]
    exact continuous_finsetSum _ fun l _ => continuous_const.mul (hm l (1 - s))
  let ν := Cusps.horocycleMeasure
  have hU : Integrable (u ∘ p) ν := (hu.comp hp).continuousOn.integrableOn_compact isCompact_Icc
  have hIn : Integrable (m j s) ν := (hm j s).continuousOn.integrableOn_compact isCompact_Icc
  have hO : Integrable outgoing ν := hOutC.continuousOn.integrableOn_compact isCompact_Icc
  have hZ : ∫ t, u (p t) ∂ν = 0 := by
    simpa only [Cusps.pullback, dite_eq_left hy₀, p, ν] using hMeanY.2
  have hI : (∫ t, m j s t ∂ν) = if i = j then (y : ℂ)^s else 0 := by
    change (∫ t in Icc (0 : ℝ) 1, m j s t) = _
    rw [← restrict_Ico_eq_restrict_Icc]
    calc
      _ = ∫ _ in Ico (0 : ℝ) 1, (if i = j then (y : ℂ)^s else 0) := by
        apply setIntegral_congr_fun measurableSet_Ico
        intro t ht
        exact original_incoming_cusp_wave_deep Γ C i j s (hT j) t ht y₀
          ((hT i).trans_le (by have hy' : Y ≤ y := hy; linarith)) (hYT.trans hy)
      _ = _ := by simp [integral_const]
  have hO' : (∫ t, outgoing t ∂ν) = β i * (y : ℂ)^(1 - s) := by
    simpa only [Cusps.pullback, dite_eq_left hy₀, outgoing, p, v, ν] using
      original_cutoff_mode_sum_horocycle_integral Γ C i (1 - s) β hT (hYT.trans hy) hy₀
  have hEmean := initial_eisenstein_constant_term_of_initial Γ C i j E hE s hs y₀
  have hDecomp : (∫ t, E j s (p t) ∂ν) =
      (if i = j then (y : ℂ)^s else 0) + β i * (y : ℂ)^(1 - s) := by
    have hEq (t : ℝ) : E j s (p t) = (u ∘ p + m j s + outgoing) t := by
      simpa only [Pi.add_apply, Function.comp_def, hOut] using hPoint (p t)
    simp_rw [hEq]
    change (∫ t, (u ∘ p + m j s) t + outgoing t ∂ν) = _
    rw [integral_add (hU.add hIn) hO]
    change (∫ t, (u ∘ p) t + m j s t ∂ν) + _ = _
    rw [integral_add hU hIn, hI, hO']
    change (∫ t, u (p t) ∂ν) + _ + _ = _
    rw [hZ, zero_add]
  have hProd : (y : ℂ)^(1 - s) * scatteringMatrix Γ C E s i j =
      (y : ℂ)^(1 - s) * β i := by
    apply add_left_cancel (a := if i = j then (y : ℂ)^s else 0)
    exact (hEmean.symm.trans hDecomp).trans (by rw [mul_comm (β i)])
  exact mul_left_cancel₀ (Complex.cpow_ne_zero_iff.mpr
    (Or.inl (Complex.ofReal_ne_zero.mpr hy₀.ne'))) hProd

theorem original_initial_scattering_eq_outgoing_of_zero_means
    {E : Fin C.count → ℂ → Q → ℂ} (hE : EisensteinIdentification Γ C E)
    (i j : Fin C.count) (s : ℂ) (hs : 1 < s.re)
    {T Y : ℝ} (hT : ∀ i, C.height i < T) (hYT : T + 1 ≤ Y) (hY : 0 < Y)
    (β : Fin C.count → ℂ) (u : Q → ℂ) (hu : Continuous u)
    (hZero : HasZeroTailMeans C Y⁻¹ u)
    (hPoint : ∀ p : Q, E j s p = u p + originalIncomingCuspWave Γ C j s T p +
      ∑ l, β l * originalIncomingCuspWave Γ C l (1 - s) T p) :
    scatteringMatrix Γ C E s i j = β i :=
  original_initial_scattering_eq_outgoing_of_zero_means_of_initial Γ C hE.1 i j s hs hT hYT hY β u hu hZero hPoint

#print axioms original_initial_scattering_eq_outgoing_of_zero_means

end WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm
