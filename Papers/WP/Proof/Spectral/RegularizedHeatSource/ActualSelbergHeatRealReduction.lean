import Papers.WP.Proof.Spectral.RegularizedHeatSource.SelbergSourceProposal
import Papers.WP.Proof.Spectral.RegularizedHeatSource.ActualDigammaGaussian
import Papers.WP.Proof.Spectral.RegularizedHeatSource.WeightedComplexLaplace
import Papers.WP.Proof.Spectral.ActualOrbitalAnalytic.ActualOrbitalHolomorphic
import Mathlib.Analysis.Analytic.IsolatedZeros

/-! Derive the exact complex-time Selberg target once the ordinary real-time
point/scattering integrability and trace identity are proved for the same lift. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Metric Topology Filter MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Stage1.RegularizedHeat

open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving
open WP.V5.Stage1.OrbitalGaussian WP.Task2.CoefficientsWindows
open WP.V5.Stage1.RegularizedHeat.SourceProposal

private def heatEnergy (r : ℝ) : ℝ := 1/4 + r^2

private theorem heatEnergy_coe (r : ℝ) : (heatEnergy r : ℂ) = 1/4 + (r : ℂ)^2 := by
  unfold heatEnergy
  push_cast
  ring

private def digammaWeight (r : ℝ) : ℂ :=
  (((deriv Complex.Gamma (1 + (r : ℂ)*Complex.I) /
    Complex.Gamma (1 + (r : ℂ)*Complex.I)).re + Real.log 2 : ℝ) : ℂ)

private def planeWeight (r : ℝ) : ℂ := (r : ℂ) * Complex.tanh (Real.pi*r)

private theorem analyticOnNhd_heatWeight_of_real_integrable (f : ℝ → ℂ)
    (h : ∀ t : ℝ, 0 < t → Integrable (fun r : ℝ => Complex.exp (-(t : ℂ)*((1/4 : ℂ)+(r : ℂ)^2)) * f r)) :
    AnalyticOnNhd ℂ (fun z => ∫ r : ℝ, Complex.exp (-z*((1/4 : ℂ)+(r : ℂ)^2)) * f r) {z : ℂ | 0 < z.re} := by
  have he : Measurable heatEnergy := (show Continuous heatEnergy by unfold heatEnergy; fun_prop).measurable
  have hI : ∀ t : ℝ, 0 < t → Integrable (fun r : ℝ => Complex.exp (-(t : ℂ)*(heatEnergy r : ℂ)) * f r) :=
    fun t ht => by simpa only [heatEnergy_coe] using h t ht
  have hf := weighted_complex_laplace_density_aestronglyMeasurable volume heatEnergy f he
    (by simpa only [Complex.ofReal_one, neg_one_mul] using hI 1 zero_lt_one)
  simpa only [heatEnergy_coe] using weighted_complex_laplace_analyticOnNhd volume heatEnergy f he hf hI

private theorem analyticOnNhd_hyperbolicPlaneHeatDensity :
    AnalyticOnNhd ℂ hyperbolicPlaneHeatDensity {z : ℂ | 0 < z.re} := by
  have h := analyticOnNhd_heatWeight_of_real_integrable planeWeight (fun t ht => by
    simpa only [planeWeight, ← mul_assoc] using
      plane_heat_integrand_integrable (t : ℂ) (by simpa only [Complex.ofReal_re] using ht))
  unfold hyperbolicPlaneHeatDensity
  simpa only [planeWeight, ← mul_assoc] using
    (analyticOnNhd_const (v := (1/(4*(Real.pi : ℂ)) : ℂ))).mul h

private theorem complex_heat_identity_of_real
    {f g : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f {z : ℂ | 0 < z.re})
    (hg : AnalyticOnNhd ℂ g {z : ℂ | 0 < z.re})
    (h : ∀ t : ℝ, 0 < t → f t = g t) : EqOn f g {z : ℂ | 0 < z.re} := by
  have hU : Convex ℝ {z : ℂ | 0 < z.re} := (convex_Ioi 0).linear_preimage Complex.reCLM.toLinearMap
  apply hf.eqOn_of_preconnected_of_mem_closure hg hU.isPreconnected (z₀ := (1 : ℂ)) (by norm_num)
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  let t : ℝ := 1 + ε/2
  have ht : 0 < t := by dsimp [t]; positivity
  have hne : (t : ℂ) ≠ 1 := by
    intro he
    have hk := congrArg Complex.re he
    rw [Complex.ofReal_re, Complex.one_re] at hk
    dsimp [t] at hk
    linarith
  refine ⟨(t : ℂ),⟨h t ht,hne⟩,?_⟩
  rw [dist_eq_norm, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  dsimp [t]
  rw [show 1 - (1 + ε/2) = -(ε/2) by ring, abs_neg, abs_of_pos (half_pos hε)]
  linarith

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  (C : Cusps.CuspAtlas Γ) (E : Fin C.count → ℂ → ActualPDE.Surface Γ → ℂ)
  (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph Γ))

local notation "ν" => PartialSpectral.pointSpectralMeasure (ActualOperator.laplacian Γ hG)
local notation "ϕ" => scatteringDeterminant Γ C E
local notation "heat" => regularizedSpectralHeat Γ C E hG

/-- The exact original scattering log derivative evaluated on the critical line. -/
def actualScatteringLogDerivativeDensity (r : ℝ) : ℂ :=
  deriv ϕ ((1/2 : ℂ) + (r : ℂ)*Complex.I) / ϕ ((1/2 : ℂ) + (r : ℂ)*Complex.I)

/-- With no original cusp there is no scattering, parabolic or critical
boundary term. This is a literal simplification of the frozen spectral side. -/
theorem regularizedSpectralHeat_cuspless (hC : C.count = 0) (z : ℂ) :
    heat z = ∫ lam : ℝ, Complex.exp (-z*(lam : ℂ)) ∂ν := by
  let : IsEmpty (Fin C.count) := Fin.isEmpty_iff.mpr hC
  have hDet : ϕ = fun _ => 1 := funext fun _ => Matrix.det_isEmpty
  simp [regularizedSpectralHeat, hDet, hC]

/-- Reduction of the original all-complex trace theorem to the remaining
literal ordinary real-time trace formula and its point/scattering absolute
convergence clauses. The parabolic digamma clause is supplied unconditionally. -/
theorem actual_selberg_heat_from_positive_real_identity
    (hReal : EisensteinIdentification Γ C E → ∀ hf : OrbitSurface.area Γ univ ≠ ⊤,
      ∀ t : ℝ, 0 < t →
        Integrable (fun lam : ℝ => Complex.exp (-(t : ℂ)*(lam : ℂ))) ν ∧
        Integrable (fun r : ℝ => Complex.exp (-(t : ℂ)*((1/4 : ℂ)+(r : ℂ)^2)) * actualScatteringLogDerivativeDensity Γ C E r) ∧
        heat (t : ℂ) = ((OrbitSurface.area Γ univ).toReal : ℂ)*hyperbolicPlaneHeatDensity (t : ℂ) +
          actualHeatOrbitalTail Γ (fun _ => 0) (t : ℂ)) :
    ClassicalActualSelbergHeatTarget Γ C E hG := by
  intro hE hf z hz
  let W := actualScatteringLogDerivativeDensity Γ C E
  let U : Set ℂ := {z | 0 < z.re}
  have hPoint (t : ℝ) (ht : 0 < t) :
      Integrable (fun lam : ℝ => Complex.exp (-(t : ℂ)*(lam : ℂ)) * (1 : ℂ)) ν := by
    simpa only [mul_one] using (hReal hE hf t ht).1
  have hPhase (t : ℝ) (ht : 0 < t) :
      Integrable (fun r : ℝ => Complex.exp (-(t : ℂ)*(heatEnergy r : ℂ)) * W r) := by
    simpa only [W,heatEnergy_coe] using (hReal hE hf t ht).2.1
  have hEnergyMeas : Measurable heatEnergy := (show Continuous heatEnergy by unfold heatEnergy; fun_prop).measurable
  have hW := weighted_complex_laplace_density_aestronglyMeasurable volume heatEnergy W hEnergyMeas
    (by simpa only [Complex.ofReal_one, neg_one_mul] using hPhase 1 zero_lt_one)
  have hPointZ := weighted_complex_laplace_integrable ν id (fun _ => (1 : ℂ))
    measurable_id aestronglyMeasurable_const (hPoint z.re hz)
  have hPhaseZ := weighted_complex_laplace_integrable volume heatEnergy W hEnergyMeas hW (hPhase z.re hz)
  refine ⟨by simpa only [id_eq,mul_one] using hPointZ,?_,actual_selberg_digamma_heat_integrable z hz,?_⟩
  · simpa only [W,actualScatteringLogDerivativeDensity,heatEnergy_coe] using hPhaseZ
  have hPointA : AnalyticOnNhd ℂ (fun w => ∫ lam : ℝ, Complex.exp (-w*(lam : ℂ)) ∂ν) U := by
    simpa only [id_eq,mul_one] using weighted_complex_laplace_analyticOnNhd ν id (fun _ => (1 : ℂ))
      measurable_id aestronglyMeasurable_const hPoint
  have hPhaseA := analyticOnNhd_heatWeight_of_real_integrable W
    (fun t ht => by simpa only [heatEnergy_coe] using hPhase t ht)
  have hDigammaA := analyticOnNhd_heatWeight_of_real_integrable digammaWeight (fun t ht =>
    actual_selberg_digamma_heat_integrable (t : ℂ) (by simpa only [Complex.ofReal_re] using ht))
  have hLast : AnalyticOnNhd ℂ (fun w : ℂ => Complex.exp (-w/4)) U :=
    fun w _ => by
      have hW : AnalyticAt ℂ (fun s : ℂ => -s/4) w := analyticAt_id.neg.div_const
      exact analyticAt_cexp.comp hW
  have hHeatA : AnalyticOnNhd ℂ heat U := by
    unfold regularizedSpectralHeat
    exact ((hPointA.sub (analyticOnNhd_const.mul hPhaseA)).add
      (analyticOnNhd_const.mul hDigammaA)).sub (analyticOnNhd_const.mul hLast)
  have hGeomA : AnalyticOnNhd ℂ (fun w =>
      ((OrbitSurface.area Γ univ).toReal : ℂ) * hyperbolicPlaneHeatDensity w +
        actualHeatOrbitalTail Γ (fun _ => 0) w) U :=
    (analyticOnNhd_const.mul analyticOnNhd_hyperbolicPlaneHeatDensity).add
      (HeatAnalytic.actual_full_orbital_heat_analyticOnNhd Γ hf)
  exact complex_heat_identity_of_real hHeatA hGeomA (fun t ht => (hReal hE hf t ht).2.2) hz

end WP.V5.Stage1.RegularizedHeat
