import Papers.WP.Proof.Spectral.CriticalScattering.Ratio
import Papers.WP.Proof.Spectral.ActualSpectralCutoff.PointLocal
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-! SAME actual continuous spectral density: real scattering logarithmic
derivative and the exact complex Gamma derivative at1+ir. No phase bound. -/
noncomputable section
set_option autoImplicit false
open Set MeasureTheory
open scoped MatrixGroups UpperHalfPlane Topology
namespace WP.V5.Stage1.RegularizedHeat.ActualSignedRadon
open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving
open WP.V5.Stage1.RegularizedHeat.SourceProposal
open WP.V5.Stage1.RegularizedHeat.CriticalScattering

lemma gamma_analyticAt_right (z : ℂ) (hz : 0<z.re) : AnalyticAt ℂ Complex.Gamma z := by
  apply DifferentiableOn.analyticAt (s:={w : ℂ|0<w.re})
  · intro w hw
    apply (Complex.differentiableAt_Gamma w ?_).differentiableWithinAt
    intro m hm
    have he:=congrArg Complex.re hm
    simp only [Complex.neg_re,Complex.natCast_re] at he
    have hm0:0≤(m:ℝ):=Nat.cast_nonneg m
    change 0<w.re at hw
    linarith
  · exact (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz

/-- This is exactly the coefficient of the pushed-forward continuous part
in SourceProposal.regularizedSpectralHeat, not a freely selected density. -/
def actualContinuousDensity
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (C : Cusps.CuspAtlas Γ) (E : Fin C.count→ℂ→ActualPDE.Surface Γ→ℂ) (r : ℝ) : ℝ :=
  -(1/(4*Real.pi))*(deriv (scatteringDeterminant Γ C E) ((1/2:ℂ)+(r:ℂ)*Complex.I)/
    scatteringDeterminant Γ C E ((1/2:ℂ)+(r:ℂ)*Complex.I)).re+
  (C.count:ℝ)/(2*Real.pi)*((deriv Complex.Gamma (1+(r:ℂ)*Complex.I)/
    Complex.Gamma (1+(r:ℂ)*Complex.I)).re+Real.log 2)

theorem actualContinuousDensity_continuous
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (C : Cusps.CuspAtlas Γ) (E : Fin C.count→ℂ→ActualPDE.Surface Γ→ℂ)
    (hE : EisensteinIdentification Γ C E) (hf : OrbitSurface.area Γ univ≠⊤) :
    Continuous (actualContinuousDensity Γ C E) := by
  apply continuous_iff_continuousAt.mpr
  intro r
  have hphi:=actual_scattering_determinant_critical Γ C E hE hf r
  have hne:scatteringDeterminant Γ C E ((1/2:ℂ)+(r:ℂ)*Complex.I)≠0 := by
    intro he
    rw [he,norm_zero] at hphi
    norm_num at hphi
  have hp : ContinuousAt (fun x : ℝ=>(deriv (scatteringDeterminant Γ C E)
      ((1/2:ℂ)+(x:ℂ)*Complex.I)/scatteringDeterminant Γ C E ((1/2:ℂ)+(x:ℂ)*Complex.I)).re) r :=
    Complex.continuous_re.continuousAt.comp'
      ((hphi.1.deriv.div hphi.1 hne).continuousAt.comp' (f:=fun x : ℝ=>(1/2:ℂ)+(x:ℂ)*Complex.I) (x:=r)
        (show ContinuousAt (fun x : ℝ=>(1/2:ℂ)+(x:ℂ)*Complex.I) r by fun_prop))
  have hgr : 0<(1+(r:ℂ)*Complex.I).re := by simp
  have hg:=gamma_analyticAt_right (1+(r:ℂ)*Complex.I) hgr
  have hgamma : ContinuousAt (fun x : ℝ=>(deriv Complex.Gamma (1+(x:ℂ)*Complex.I)/
      Complex.Gamma (1+(x:ℂ)*Complex.I)).re) r :=
    Complex.continuous_re.continuousAt.comp'
      ((hg.deriv.div hg (Complex.Gamma_ne_zero_of_re_pos hgr)).continuousAt.comp' (f:=fun x : ℝ=>1+(x:ℂ)*Complex.I) (x:=r)
        (show ContinuousAt (fun x : ℝ=>1+(x:ℂ)*Complex.I) r by fun_prop))
  exact (hp.const_mul _).add ((hgamma.add_const _).const_mul _)

end WP.V5.Stage1.RegularizedHeat.ActualSignedRadon
