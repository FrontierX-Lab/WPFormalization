import Papers.WP.Proof.Spectral.CriticalScattering.Ratio
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.MeanValue

/-! The actual scattering determinant has a global real-line phase, obtained
by integrating its actual logarithmic derivative. No phase, growth estimate,
pole decomposition or variation bound is an input. The phase is normalized
relative to the actual value at r=0, including the zero-cusp case. -/
noncomputable section
set_option autoImplicit false
open scoped MatrixGroups UpperHalfPlane
namespace WP.V5.Stage1.RegularizedHeat.ScatteringPhase
open Set MeasureTheory WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving
open WP.V5.Stage1.RegularizedHeat.SourceProposal
open WP.V5.Stage1.RegularizedHeat.CriticalScattering

def logarithmicDensity
    (Γ : Subgroup SL(2, ℝ))
    (C : Cusps.CuspAtlas Γ) (E : Fin C.count → ℂ → ActualPDE.Surface Γ → ℂ)
    (r : ℝ) : ℝ :=
  (deriv (scatteringDeterminant Γ C E) ((1/2:ℂ)+(r:ℂ)*Complex.I) /
    scatteringDeterminant Γ C E ((1/2:ℂ)+(r:ℂ)*Complex.I)).re

def phase
    (Γ : Subgroup SL(2, ℝ))
    (C : Cusps.CuspAtlas Γ) (E : Fin C.count → ℂ → ActualPDE.Surface Γ → ℂ)
    (r : ℝ) : ℝ := ∫u in (0:ℝ)..r, logarithmicDensity Γ C E u

theorem logarithmicDensity_continuous
    (Γ : Subgroup SL(2, ℝ)) [hdiscrete : DiscreteTopology Γ] [hfree : IsCancelSMul Γ ℍ]
    (C : Cusps.CuspAtlas Γ) (E : Fin C.count → ℂ → ActualPDE.Surface Γ → ℂ)
    (hE : EisensteinIdentification Γ C E) (hf : OrbitSurface.area Γ univ ≠ ⊤) :
    Continuous (logarithmicDensity Γ C E) := by
  apply continuous_iff_continuousAt.mpr
  intro r
  have hp:=actual_scattering_determinant_critical Γ C E hE hf r
  have hn:scatteringDeterminant Γ C E ((1/2:ℂ)+(r:ℂ)*Complex.I) ≠ 0 := by
    intro hz
    rw [hz,norm_zero] at hp
    norm_num at hp
  exact Complex.continuous_re.continuousAt.comp'
    ((hp.1.deriv.div hp.1 hn).continuousAt.comp'
      (f:=fun x:ℝ=>(1/2:ℂ)+(x:ℂ)*Complex.I) (x:=r) (by fun_prop))

theorem phase_hasDerivAt
    (Γ : Subgroup SL(2, ℝ)) [hdiscrete : DiscreteTopology Γ] [hfree : IsCancelSMul Γ ℍ]
    (C : Cusps.CuspAtlas Γ) (E : Fin C.count → ℂ → ActualPDE.Surface Γ → ℂ)
    (hE : EisensteinIdentification Γ C E) (hf : OrbitSurface.area Γ univ ≠ ⊤)
    (r : ℝ) : HasDerivAt (phase Γ C E) (logarithmicDensity Γ C E r) r := by
  have hc:=logarithmicDensity_continuous Γ C E hE hf
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 r)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

theorem phase_deriv
    (Γ : Subgroup SL(2, ℝ)) [hdiscrete : DiscreteTopology Γ] [hfree : IsCancelSMul Γ ℍ]
    (C : Cusps.CuspAtlas Γ) (E : Fin C.count → ℂ → ActualPDE.Surface Γ → ℂ)
    (hE : EisensteinIdentification Γ C E) (hf : OrbitSurface.area Γ univ ≠ ⊤)
    (r : ℝ) : deriv (phase Γ C E) r=logarithmicDensity Γ C E r :=
  (phase_hasDerivAt Γ C E hE hf r).deriv

theorem phase_zero
    (Γ : Subgroup SL(2, ℝ))
    (C : Cusps.CuspAtlas Γ) (E : Fin C.count → ℂ → ActualPDE.Surface Γ → ℂ) :
    phase Γ C E 0=0 := by simp only [phase,intervalIntegral.integral_same]

/-- This is an actual phase, not merely a named primitive: it recovers the
same computed determinant on the entire critical line. -/
theorem determinant_eq_phase
    (Γ : Subgroup SL(2, ℝ)) [hdiscrete : DiscreteTopology Γ] [hfree : IsCancelSMul Γ ℍ]
    (C : Cusps.CuspAtlas Γ) (E : Fin C.count → ℂ → ActualPDE.Surface Γ → ℂ)
    (hE : EisensteinIdentification Γ C E) (hf : OrbitSurface.area Γ univ ≠ ⊤)
    (r : ℝ) :
    scatteringDeterminant Γ C E ((1/2:ℂ)+(r:ℂ)*Complex.I)=
      scatteringDeterminant Γ C E (1/2)*Complex.exp (Complex.I*(phase Γ C E r:ℂ)) := by
  let φ:=scatteringDeterminant Γ C E
  let f:ℝ → ℂ:=fun u=>φ ((1/2:ℂ)+(u:ℂ)*Complex.I)
  let b:ℝ → ℂ:=fun u=>Complex.exp (-Complex.I*(phase Γ C E u:ℂ))
  have hder (u:ℝ):HasDerivAt (fun x=>f x*b x) 0 u := by
    have hp:=actual_scattering_determinant_critical Γ C E hE hf u
    have hn:φ ((1/2:ℂ)+(u:ℂ)*Complex.I) ≠ 0 := by
      change AnalyticAt ℂ φ ((1/2:ℂ)+(u:ℂ)*Complex.I) ∧
        ‖φ ((1/2:ℂ)+(u:ℂ)*Complex.I)‖=1 at hp
      intro hz
      rw [hz,norm_zero] at hp
      norm_num at hp
    have hφ:HasDerivAt f (deriv φ ((1/2:ℂ)+(u:ℂ)*Complex.I)*Complex.I) u := by
      simpa only [φ,f,Function.comp_def,one_mul,id_eq] using
        (hp.1.differentiableAt.hasDerivAt.comp (u:ℂ)
          (((hasDerivAt_id (u:ℂ)).mul_const Complex.I).const_add (1/2:ℂ))).comp_ofReal
    have he:(logarithmicDensity Γ C E u:ℂ)=
        deriv φ ((1/2:ℂ)+(u:ℂ)*Complex.I)/f u := by
      apply Complex.ext
      · rfl
      · exact (actual_scattering_ratio_real Γ C E hE hf u).symm
    have hfac:deriv φ ((1/2:ℂ)+(u:ℂ)*Complex.I)=
        (logarithmicDensity Γ C E u:ℂ)*f u := (div_eq_iff hn).mp he.symm
    have hb:HasDerivAt b (b u*(-Complex.I*(logarithmicDensity Γ C E u:ℂ))) u := by
      exact (((phase_hasDerivAt Γ C E hE hf u).ofReal_comp).const_mul (-Complex.I)).cexp
    convert hφ.mul hb using 1
    rw [hfac]
    ring
  have heq:=is_const_of_deriv_eq_zero (fun u=>(hder u).differentiableAt)
    (fun u=>(hder u).deriv) r 0
  have hb:b 0=1 := by simp only [b,phase_zero,Complex.ofReal_zero,mul_zero,Complex.exp_zero]
  have hf0:f 0=φ (1/2) := by simp only [f,Complex.ofReal_zero,zero_mul,add_zero]
  rw [hb,hf0,mul_one] at heq
  have he:Complex.exp (-Complex.I*(phase Γ C E r:ℂ))*
      Complex.exp (Complex.I*(phase Γ C E r:ℂ))=1 := by
    rw [←Complex.exp_add]
    simp only [neg_mul,neg_add_cancel,Complex.exp_zero]
  calc
    _=f r:=rfl
    _=f r*(b r*Complex.exp (Complex.I*(phase Γ C E r:ℂ))) := by rw [he,mul_one]
    _=φ (1/2)*Complex.exp (Complex.I*(phase Γ C E r:ℂ)) := by rw [←mul_assoc,heq]

end WP.V5.Stage1.RegularizedHeat.ScatteringPhase
