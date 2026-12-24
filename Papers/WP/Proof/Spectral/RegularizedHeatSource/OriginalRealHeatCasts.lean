import Papers.WP.Proof.Spectral.RegularizedHeatSource.SmallTimeOrbital
import Papers.WP.Proof.Spectral.RegularizedHeatSource.PlaneDensity

/-! The actual positive real spectral and orbital heat values in their
literal complex formulas use the corresponding real scalars. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory
open scoped MatrixGroups UpperHalfPlane Topology

namespace WP.V5.Stage1.RegularizedHeat

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open WP.V5.Stage1.OrbitalGaussian WP.Task2.CoefficientsWindows

/-- The shifted spectral heat factor is the real Gaussian at positive
real time, with the original one-quarter spectral shift. -/
theorem original_real_critical_gaussian (t r : ℝ) :
    Complex.exp (-(t:ℂ)*((1/4:ℂ)+(r:ℂ)^2)) =
      ((Real.exp (-t*((1/4:ℝ)+r^2))):ℂ) := by
  rw [Complex.ofReal_exp]
  congr 1
  push_cast
  ring

/-- Real readout of the original complex hyperbolic-plane heat density. -/
theorem original_plane_heat_positive_real (t : ℝ) :
    hyperbolicPlaneHeatDensity (t:ℂ) =
      (((1/(4*Real.pi))*(∫ r : ℝ,Real.exp (-t*((1/4:ℝ)+r^2))*(r*Real.tanh (Real.pi*r)))):ℝ) := by
  unfold hyperbolicPlaneHeatDensity
  push_cast
  congr 1
  rw [←integral_complex_ofReal]
  apply integral_congr_ae
  exact ae_of_all _ fun r => by
    change Complex.exp (-(t:ℂ)*((1/4:ℂ)+(r:ℂ)^2))*(r:ℂ)*Complex.tanh ((Real.pi:ℂ)*(r:ℂ))=
      ((Real.exp (-t*((1/4:ℝ)+r^2))*(r*Real.tanh (Real.pi*r))):ℝ)
    rw [original_real_critical_gaussian,tanh_pi_mul_real]
    push_cast
    ring

/-- The full actual primitive heat tail at a positive real parameter is
real. Its original complex value equals the cast of the same real part. -/
theorem original_primitive_heat_positive_real (Γ : Subgroup SL(2,ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (hArea : OrbitSurface.area Γ univ≠⊤)
    (t : ℝ) (ht : 0<t) :
    ((((actualHeatOrbitalTail Γ (fun _ => 0) (t:ℂ)).re):ℝ):ℂ)=actualHeatOrbitalTail Γ (fun _ => 0) (t:ℂ) := by
  let F (p : Classes.Primitive Γ×ℕ) := cutoffHeatRepetition (Classes.length Γ p.1) (fun _ => 0) (t:ℂ) p.2
  have hSum : Summable F := full_orbital_heat_summable Γ hArea (t:ℂ) (by simpa using ht)
  have hReal (p : Classes.Primitive Γ×ℕ) : (F p).im=0 := by
    dsimp only [F,cutoffHeatRepetition]
    rw [geodesic_heat_kernel_of_real ht,←Complex.ofReal_mul,←Complex.ofReal_div,Complex.ofReal_im]
  apply Complex.ext
  · exact Complex.ofReal_re _
  · change 0=Complex.imCLM (∑' p,F p)
    rw [Complex.imCLM.map_tsum hSum]
    simp only [Complex.imCLM_apply,hReal,tsum_zero]

end WP.V5.Stage1.RegularizedHeat
