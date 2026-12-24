import Papers.WP.Proof.Spectral.FixedEnergy.ActualExpectedSpectrum
import Papers.WP.Proof.Spectral.Hecke.Profile.EdgeProfileBasics
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-! The relative fixed-deficit trace (K.23) on the actual closed-operator
eigenvalues. The model uses the paper's literal flat waist coordinate. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency.types false

universe u v w
namespace WP.V5.Stage1.FixedEnergy
open WP WP.External WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next
open WP.V5.Spectral WP.V5.Spectral.CriticalCountProof WP.V5.Spectral.CriticalMeanProof
open WP.V5.Spectral.NormalQuadraticWaist WP.V5.Spectral.HeckeProfileProof
open WP.V5.Spectral.NativeFullAssembly WP.External.PlanarJordanGeometry WP.External.PlanarRegionGeometry
open WP.V5.Spectral.FunnelEnergyProof
open Set Filter MeasureTheory Real
open scoped _root_.Topology CompactlySupported ENNReal

def waistCoordinate (s : ℝ) : ℝ := 2 * (cosh (s / 2) - 1)

private theorem waistCoordinate_nonneg (s : ℝ) : 0 ≤ waistCoordinate s := by
  dsimp only [waistCoordinate]
  linarith [one_le_cosh (s / 2)]

private theorem waistCoordinate_image : waistCoordinate '' Ioi (0 : ℝ) = Ioi 0 := by
  ext y
  constructor
  · rintro ⟨s,hs,rfl⟩
    have hs0 : 0 < s := hs
    have hc : cosh 0 < cosh (s / 2) := cosh_strictMonoOn
      (show 0 ∈ Ici (0 : ℝ) by simp) (show s / 2 ∈ Ici (0 : ℝ) by
        exact div_nonneg hs0.le (by norm_num)) (div_pos hs0 (by norm_num))
    change 0 < waistCoordinate s
    rw [cosh_zero] at hc
    dsimp only [waistCoordinate]
    linarith
  · intro hy
    have harg : 1 < 1 + y / 2 := by change 0 < y at hy; linarith
    refine ⟨2 * arcosh (1 + y / 2), mul_pos (by norm_num) (arcosh_pos harg), ?_⟩
    unfold waistCoordinate
    rw [show (2 * arcosh (1 + y / 2)) / 2 = arcosh (1 + y / 2) by ring,
      cosh_arcosh harg.le]
    ring

private theorem waistCoordinate_derivative (s : ℝ) :
    HasDerivAt waistCoordinate (sinh (s / 2)) s := by
  convert (((hasDerivAt_cosh (s / 2)).comp s ((hasDerivAt_id s).div_const 2)).sub_const 1).const_mul 2 using 1
  · rfl
  · ring

private theorem waistCoordinate_monotone : MonotoneOn waistCoordinate (Ioi (0 : ℝ)) := by
  intro a ha b hb hab
  have ha0 : 0 < a := ha
  have hb0 : 0 < b := hb
  have hc := cosh_strictMonoOn.monotoneOn
    (show a / 2 ∈ Ici (0 : ℝ) from div_nonneg ha0.le (by norm_num))
    (show b / 2 ∈ Ici (0 : ℝ) from div_nonneg hb0.le (by norm_num))
    (show a / 2 ≤ b / 2 by linarith)
  dsimp only [waistCoordinate]
  linarith

/-- The physical energy corresponding to the original nonnegative
flat waist coordinate. At y=0 it is the included endpoint E=0. -/
def deficitProfileEnergy (y : ℝ) (_hy : 0 ≤ y) : ActualOperator.LowEnergy :=
  if h : (1 / 4 - edgeProfile y) ∈ Ico (0 : ℝ) (1 / 4) then
    ⟨1 / 4 - edgeProfile y, h⟩
  else ⟨0, le_rfl, by norm_num⟩

theorem deficitProfileEnergy_val (y : ℝ) (hy : 0 ≤ y) :
    (deficitProfileEnergy y hy).val = 1 / 4 - edgeProfile y := by
  have h := edgeProfile_bounds y hy
  rw [deficitProfileEnergy, dite_eq_left ⟨sub_nonneg.mpr h.2, sub_lt_self _ h.1⟩]

/-- Zero extension off the nonnegative domain of the source profile. -/
def deficitProfileTest (f : ActualOperator.LowEnergy → ℝ) (y : ℝ) : ℝ :=
  if hy : 0 ≤ y then f (deficitProfileEnergy y hy) else 0

theorem deficitProfileEnergy_coordinate (F : ActualFunnelFamily) (s : Waist) :
    deficitProfileEnergy (waistCoordinate s.val) (waistCoordinate_nonneg s.val) =
      fixedEnergyToSpectrum F s := by
  have hcosh : cosh (s.val / 2) = 2 * cosh (s.val / 4)^2 - 1 := by
    rw [show s.val / 2 = 2 * (s.val / 4) by ring, cosh_two_mul]
    linarith [cosh_sq_sub_sinh_sq (s.val / 4)]
  have hw : sqrt (4 + waistCoordinate s.val) = 2 * cosh (s.val / 4) := by
    rw [show 4 + waistCoordinate s.val = (2 * cosh (s.val / 4))^2 by
      dsimp only [waistCoordinate]
      rw [hcosh]
      ring, sqrt_sq (by positivity)]
  apply Subtype.ext
  rw [deficitProfileEnergy_val]
  change 1 / 4 - edgeProfile (waistCoordinate s.val) = actualFunnelEnergy F s
  rw [edgeProfile, hw, actual_funnel_deficit F s]
  ring

/-- The literal factor and Jacobian in the fixed-deficit model mean. -/
theorem fixed_energy_integral_flat_waist (F : ActualFunnelFamily)
    (f : C_c(ActualOperator.LowEnergy,ℝ)) :
    (∫ E, f E ∂fixedEnergyLimitMeasure F) =
      edgeIntensityConstant * ∫ y in Ici (0 : ℝ), deficitProfileTest f y := by
  have hβ : Measurable (fixedEnergyToSpectrum F) := by
    rw [fixedEnergyToSpectrum_eq]
    exact (WP.V5.Stage1.PantsEnergy.waistToEnergy_continuous actual_model_energy_range).measurable
  have hpoint (s : Waist) : deficitProfileTest f (waistCoordinate s.val) = f (fixedEnergyToSpectrum F s) := by
    rw [deficitProfileTest, dite_eq_left (waistCoordinate_nonneg s.val), deficitProfileEnergy_coordinate]
  unfold fixedEnergyLimitMeasure
  have hfm : AEStronglyMeasurable (fun E : ActualOperator.LowEnergy => f E)
      (fixedEnergyWaistMeasure.map (fixedEnergyToSpectrum F)) := f.continuous.measurable.aestronglyMeasurable
  rw [integral_map hβ.aemeasurable hfm]
  have hpull := (MeasurableEmbedding.subtype_coe (s := Ioi (0 : ℝ)) measurableSet_Ioi).integral_map
    (μ := fixedEnergyWaistMeasure) (fun s => deficitProfileTest f (waistCoordinate s))
  change (∫ s, deficitProfileTest f (waistCoordinate s)
      ∂fixedEnergyWaistMeasure.map (fun s : Waist => s.val)) =
    (∫ s : Waist, deficitProfileTest f (waistCoordinate s.val) ∂fixedEnergyWaistMeasure) at hpull
  simp_rw [hpoint] at hpull
  rw [← hpull, fixed_waist_pushforward_half, integral_smul_measure, physicalWaistWeightMeasure]
  let density := fun s : ℝ => Real.sinh (s / 2) / (4 * Real.pi ^ 2)
  have hd : Measurable (fun s => ENNReal.ofReal (density s)) := by
    have : Continuous density := by dsimp only [density]; fun_prop
    exact this.measurable.ennreal_ofReal
  rw [integral_withDensity_eq_integral_toReal_smul hd
    (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  norm_num only [ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  have hJ := integral_image_eq_integral_deriv_smul_of_monotoneOn
    (f := waistCoordinate) (f' := fun s => sinh (s/2)) measurableSet_Ioi
    (fun s _ => (waistCoordinate_derivative s).hasDerivWithinAt)
    waistCoordinate_monotone (deficitProfileTest f)
  rw [waistCoordinate_image] at hJ
  rw [integral_Ici_eq_integral_Ioi, hJ]
  simp only [smul_eq_mul]
  rw [← integral_const_mul, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro s hs
  dsimp only
  rw [ENNReal.toReal_ofReal (show 0 ≤ density s by
    apply div_nonneg (sinh_nonneg_iff.mpr (div_nonneg hs.le (by norm_num))) (by positivity))]
  dsimp only [density, edgeIntensityConstant]
  ring

theorem rare_cusp_density (g n : ℕ → ℕ) (hg : Tendsto g atTop atTop)
    (hRare : Tendsto (fun i => (n i : ℝ) / sqrt (g i : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun i => (n i : ℝ) / g i) atTop (𝓝 0) := by
  have hs : Tendsto (fun i => sqrt (g i : ℝ)) atTop atTop :=
    tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hg)
  have hinv : Tendsto (fun i => (sqrt (g i : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hs
  have h := hRare.mul hinv
  simp only [zero_mul] at h
  apply h.congr
  intro i
  simp only [div_eq_mul_inv, mul_assoc, ← mul_inv, mul_self_sqrt (Nat.cast_nonneg _)]

/-- Equation (K.23) for continuous compact energy tests, with the literal
normalization, all positive multiplicities and the exact model integral.
In the paper's deficit notation the test is f(E)=φ(1/4−E). -/
theorem actual_rare_deficit_relative_trace {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (H : HyperbolicCurveGeometry.{u,v,w} G)
    (A : HuangCarrierGeometry G H)
    (B : SourceBundle A.ambient A.complete_domain) (W : ClassicalWPSource B)
    (D : ClassicalBorderedWPSource W A.bordered)
    (S : SpectralGeometry H) (R : HuangSpectralRealization G H A S)
    (hGraph : Wrappers.SourceGraphCertificates W)
    (F : SchulzeExact.NormalSourceFamily) (BG : ∀ s : Waist, CoreGeodesicBackground s)
    (J : PlanarJordanClassics) (PC : PlanarRegionClassics) (b : HuangBump)
    (g n : ℕ → ℕ) (hg : Tendsto g atTop atTop) (hn : Tendsto n atTop atTop)
    (hRare : Tendsto (fun i => (n i : ℝ) / sqrt (g i : ℝ)) atTop (𝓝 0))
    (f : C_c(ActualOperator.LowEnergy,ℝ)) :
    let μ := edgeIntensityConstant * ∫ y in Ici (0 : ℝ), deficitProfileTest f y
    Tendsto (fun i => ((∫ X,actualPositiveEnergyTest W hGraph (g i) (n i) X f
      ∂wpProbability G (g i) (n i)) - ((n i : ℝ) * (n i - 1 : ℝ) / g i) * μ) /
        ((n i : ℝ)^2 / g i)) atTop (𝓝 0) := by
  dsimp only
  let μ := edgeIntensityConstant * ∫ y in Ici (0 : ℝ), deficitProfileTest f y
  let scale : ℕ → ℝ := fun i => (n i : ℝ)^2 / g i
  let α : ℕ → ℝ := fun i => (n i : ℝ) * (n i - 1 : ℝ) / g i
  have h := actual_fixed_energy_expected_spectrum_of_sublinear_cusps G H A B W D S R hGraph
    F BG J PC b g n hg hn (rare_cusp_density g n hg hRare) f
  have hleft := h.2
  simp only [integral_div, fixed_energy_integral_flat_waist] at hleft
  have hi : Tendsto (fun i => (n i : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hn)
  have hα : Tendsto (fun i => α i / scale i) atTop (𝓝 1) := by
    have hh := hi.const_sub 1
    simp only [sub_zero] at hh
    apply hh.congr'
    filter_upwards [hg.eventually (eventually_ge_atTop 1), hn.eventually (eventually_ge_atTop 1)]
      with i hgi hni
    have hg0 : (g i : ℝ) ≠ 0 := by exact_mod_cast (show g i ≠ 0 by omega)
    have hn0 : (n i : ℝ) ≠ 0 := by exact_mod_cast (show n i ≠ 0 by omega)
    dsimp only [α,scale]
    field_simp [hg0,hn0]
  have hdiff := hleft.sub (hα.mul_const μ)
  simp only [one_mul, μ, sub_self] at hdiff
  apply hdiff.congr
  intro i
  change (∫ X, actualPositiveEnergyTest W hGraph (g i) (n i) X f
    ∂wpProbability G (g i) (n i)) / scale i - α i / scale i * μ = _
  change _ = (_ - α i * μ) / scale i
  ring

/-- Any continuous physical-deficit test vanishing near the continuous
spectrum gives a compact test on the original half-open energy interval. -/
def fixedPhysicalDeficitTest (φ : ℝ → ℝ) (hφ : Continuous φ) (δ : ℝ) (hδ : 0 < δ)
    (hzero : ∀ d : ℝ, 0 ≤ d → d < δ → φ d = 0) : C_c(ActualOperator.LowEnergy,ℝ) where
  toFun E := φ (1 / 4 - E.val)
  continuous_toFun := hφ.comp (continuous_const.sub continuous_subtype_val)
  hasCompactSupport' := by
    let a : ℝ := 1 / 4 - δ
    let q : Icc (0 : ℝ) a → ActualOperator.LowEnergy := fun E =>
      ⟨E.val, E.property.1, E.property.2.trans_lt (by dsimp only [a]; linarith)⟩
    have hq : Continuous q := continuous_subtype_val.subtype_mk _
    let : CompactSpace (Icc (0 : ℝ) a) := isCompact_iff_compactSpace.mp isCompact_Icc
    have he : Set.range q = {E : ActualOperator.LowEnergy | E.val ≤ a} := by
      ext E
      constructor
      · rintro ⟨F,rfl⟩
        exact F.property.2
      · intro hE
        exact ⟨⟨E.val,E.property.1,hE⟩,Subtype.ext rfl⟩
    have hc : IsCompact {E : ActualOperator.LowEnergy | E.val ≤ a} := by
      rw [←he]
      exact isCompact_range hq
    apply hc.of_isClosed_subset isClosed_closure
    apply closure_minimal _ (isClosed_le continuous_subtype_val continuous_const)
    intro E hE
    by_contra hn
    have hd : 1 / 4 - E.val < δ := by
      have hh : a < E.val := lt_of_not_ge hn
      dsimp only [a] at hh
      linarith
    exact hE (hzero _ (sub_nonneg.mpr E.property.2.le) hd)

/-- The author's (K.23) with the stated fixed physical-deficit test and
the exact untransformed integral against h_* in the flat waist variable. -/
theorem actual_rare_fixed_physical_deficit_trace {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (H : HyperbolicCurveGeometry.{u,v,w} G)
    (A : HuangCarrierGeometry G H)
    (B : SourceBundle A.ambient A.complete_domain) (W : ClassicalWPSource B)
    (D : ClassicalBorderedWPSource W A.bordered)
    (S : SpectralGeometry H) (R : HuangSpectralRealization G H A S)
    (hGraph : Wrappers.SourceGraphCertificates W)
    (F : SchulzeExact.NormalSourceFamily) (BG : ∀ s : Waist, CoreGeodesicBackground s)
    (J : PlanarJordanClassics) (PC : PlanarRegionClassics) (b : HuangBump)
    (g n : ℕ → ℕ) (hg : Tendsto g atTop atTop) (hn : Tendsto n atTop atTop)
    (hRare : Tendsto (fun i => (n i : ℝ) / sqrt (g i : ℝ)) atTop (𝓝 0))
    (φ : ℝ → ℝ) (hφ : Continuous φ) (δ : ℝ) (hδ : 0 < δ)
    (hzero : ∀ d : ℝ, 0 ≤ d → d < δ → φ d = 0) :
    let f := fixedPhysicalDeficitTest φ hφ δ hδ hzero
    let μ := edgeIntensityConstant * ∫ y in Ici (0 : ℝ), φ (edgeProfile y)
    Tendsto (fun i => ((∫ X,actualPositiveEnergyTest W hGraph (g i) (n i) X f
      ∂wpProbability G (g i) (n i)) - ((n i : ℝ) * (n i - 1 : ℝ) / g i) * μ) /
        ((n i : ℝ)^2 / g i)) atTop (𝓝 0) := by
  let f := fixedPhysicalDeficitTest φ hφ δ hδ hzero
  have h := actual_rare_deficit_relative_trace G H A B W D S R hGraph F BG J PC b g n hg hn hRare f
  have he : (∫ y in Ici (0 : ℝ), deficitProfileTest f y) =
      ∫ y in Ici (0 : ℝ), φ (edgeProfile y) := by
    apply setIntegral_congr_fun measurableSet_Ici
    intro y hy
    rw [deficitProfileTest, dite_eq_left (show 0 ≤ y from hy)]
    change φ (1 / 4 - (deficitProfileEnergy y hy).val) = φ (edgeProfile y)
    rw [deficitProfileEnergy_val]
    congr 1
    ring
  simpa only [he, f] using h

end WP.V5.Stage1.FixedEnergy
