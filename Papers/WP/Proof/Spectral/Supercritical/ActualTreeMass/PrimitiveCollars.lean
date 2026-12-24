import Papers.WP.Proof.Spectral.Supercritical.PrimitiveFermiPeriodic.Tube
import Papers.WP.Proof.Geometry.ActualComplexHalfCollarMass.ActualSimpleFullCollarMass
import Papers.WP.Proof.Geometry.ActualFiniteNeckDirichlet.DisjointSimpleNecks

/-! Actual primitive collars: genuine full Fourier mass estimate and
geometrically disjoint physical cells on the SAME ambient quotient. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal Classical
namespace WP.V5.Stage1.ActualTreeMass
open WP.V5.Stage1.FermiCollar WP.V5.Stage1.FermiCollar.ClassicalTargets
open WP.V5.Stage1.PrimitiveFermiPeriodic
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut Axial Axial.Classification FreeLoops
open WP.V5.Task2.CriticalMoving

variable (Gamma : Subgroup SL(2,ℝ)) [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]

/-- All Fourier modes, both physical endpoints and the actual local
Dirichlet energy, with no supplied mass/error estimate. -/
theorem actual_primitive_trimming_collar_mass
    (c : Classes.Primitive Gamma)
    (hs : InjOn (OrbitSurface.projection Gamma ∘ (Classes.representative Gamma c).axis)
      (Ico 0 (Classes.length Gamma c)))
    (b : ℝ) (hb : Classes.length Gamma c<b) (hsmall : b≤(2*Real.exp 1)⁻¹)
    (u : OrbitSurface Gamma→ℂ)
    (hu : ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift Gamma u) UpperHalfPlane.upperHalfPlaneSet) :
    (∫x in actualPrimitiveTrimmingCollar Gamma c b,‖u x‖^2∂OrbitSurface.area Gamma)≤
      2*b*((‖∫theta,u (OrbitSurface.projection Gamma ((actualPrimitiveFermiChart Gamma c).symm
        (physicalTrimmingRadius (Classes.length Gamma c) b,theta)))∂circleMeasure‖^2)+
        (‖∫theta,u (OrbitSurface.projection Gamma ((actualPrimitiveFermiChart Gamma c).symm
          (-physicalTrimmingRadius (Classes.length Gamma c) b,theta)))∂circleMeasure‖^2))+
      8*∫x in actualPrimitiveTrimmingCollar Gamma c b,
        complexSurfaceGradientDensity Gamma u hu x∂OrbitSurface.area Gamma := by
  let rep:=Classes.representative Gamma c
  let gamma:=primitiveFermiDeck Gamma c
  have hper : Classes.length Gamma c=translationLength (gamma:SL(2,ℝ)) :=
    representedAxis_period_eq Gamma rep gamma ((deckEquiv Gamma).apply_symm_apply rep.deck).symm
  let R:=physicalTrimmingRadius (Classes.length Gamma c) b
  have hR : 0<R:=physicalTrimmingRadius_pos _ b (Classes.length_pos Gamma c) hb
  have hw : R≤Real.arsinh (1/Real.sinh (translationLength (gamma:SL(2,ℝ))/2)) := by
    rw [←hper]
    have hh:=physical_trimming_outer_unit_lt_standard _ b (Classes.length_pos Gamma c) hb hsmall
    dsimp only [R]
    linarith only [hh]
  have hb1 : b≤1 := by
    have hd : 1≤2*Real.exp 1 := by linarith [Real.add_one_le_exp (1:ℝ)]
    exact hsmall.trans ((inv_le_one₀ (by positivity : 0<2*Real.exp 1)).mpr hd)
  have hcirc : translationLength (gamma:SL(2,ℝ))*Real.cosh R≤1 := by
    rw [←hper,physical_trimming_circumference _ b (Classes.length_pos Gamma c) hb.le]
    exact hb1
  have hm:=actual_simple_loop_full_collar_mass Gamma u hu (primitiveLoop Gamma rep)
    (primitiveLoop_simple_of_period_inj Gamma rep hs) (primitiveLift Gamma rep) (fun _=>rfl)
    gamma (primitiveLift_endpoints Gamma rep) (primitiveFermiDeck_hyperbolic Gamma c) R hR hw hcirc
  dsimp only at hm
  rw [←hper] at hm
  have havg (r : ℝ) : actualRadialCoefficient (complexConjugatedFermiPullback Gamma u
      (conjugator gamma (primitiveFermiDeck_hyperbolic Gamma c)) (Classes.length Gamma c)) 0 r=
      ∫theta,u (OrbitSurface.projection Gamma ((actualPrimitiveFermiChart Gamma c).symm (r,theta)))∂circleMeasure := by
    simp [actualRadialCoefficient,actualCircleCoefficient,circleMode,complexConjugatedFermiPullback,
      actual_primitive_fermi_symm_formula,circleMeasure,intervalIntegral.integral_of_le zero_le_one,
      integral_Icc_eq_integral_Ioc,gamma]
  rw [havg R,havg (-R)] at hm
  have hset : OrbitSurface.projection Gamma '' conjugatedFermiPeriodStrip
      (conjugator gamma (primitiveFermiDeck_hyperbolic Gamma c)) (Classes.length Gamma c) R=
      actualPrimitiveTrimmingCollar Gamma c b :=
    (actual_primitive_trimming_collar_eq_actualCollarImage Gamma c b).symm
  rw [hset] at hm
  dsimp only [R] at hm
  exact hm.trans (by
    have harea:=physical_trimmed_half_area_le _ b (Classes.length_pos Gamma c) hb.le
    have hmul:=mul_le_mul_of_nonneg_right harea (add_nonneg
      (sq_nonneg (‖∫theta,u (OrbitSurface.projection Gamma ((actualPrimitiveFermiChart Gamma c).symm
        (physicalTrimmingRadius (Classes.length Gamma c) b,theta)))∂circleMeasure‖))
      (sq_nonneg (‖∫theta,u (OrbitSurface.projection Gamma ((actualPrimitiveFermiChart Gamma c).symm
        (-physicalTrimmingRadius (Classes.length Gamma c) b,theta)))∂circleMeasure‖)))
    nlinarith only [hmul])

end WP.V5.Stage1.ActualTreeMass
