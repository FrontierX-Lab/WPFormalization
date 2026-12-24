import Papers.WP.Proof.Spectral.RegularizedHeatSource.DeterminantOrbitalMellinSource
import Papers.WP.Proof.Spectral.RegularizedHeatSource.DeterminantSelbergLimit
import Papers.WP.Proof.Spectral.RegularizedHeatSource.GeometricMellinPlane
import Papers.WP.Proof.Spectral.RegularizedHeatSource.GeometricMellinDerivative
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-! The literal geometric zeta function (19.16) on the original WP surface. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0

universe u v w
namespace WP.V5.Stage1.RegularizedHeat

open Set Filter MeasureTheory WP WP.External
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Spectral.DetectorProof
open WP.V5.Stage1.OrbitalGaussian
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open WP.V5.Stage1.CoherentLift WP.V5.Task2.CriticalMoving.Wrappers
open WP.V5.Stage1.ActualEisensteinResidualSource
open WP.Task2.CoefficientsWindows
open scoped _root_.Topology MatrixGroups UpperHalfPlane

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {B : SourceBundle A hc}
  (W : ClassicalWPSource B) (hGraph : SourceGraphCertificates W)
  (E : SourceEisensteinFamily W hGraph) (hE : SourceEisensteinIdentification W hGraph E)

/-- The native full orbital heat is real on the positive real axis, using
the same convergent series as the complex source heat. -/
theorem actual_wp_full_heat_orbital_ofReal (W : ClassicalWPSource B)
    {g n : ℕ} (hs : WP.Stable g n) (X : G.Moduli g n (fun _=>0)) (t : ℝ) (ht : 0<t) :
    actualWpFullHeatOrbital W X (t:ℂ) =
      ((actualWpFullHeatOrbital W X (t:ℂ)).re:ℂ) := by
  let Γ := (sourceLift W g n hs X).group
  let K (p : Classes.Primitive Γ × ℕ) :=
    cutoffHeatRepetition (Classes.length Γ p.1) (fun _ => 0) (t:ℂ) p.2
  have hK (p : Classes.Primitive Γ × ℕ) : K p = ((K p).re:ℂ) := by
    dsimp only [K,cutoffHeatRepetition]
    rw [geodesic_heat_kernel_of_real ht]
    rw [←Complex.ofReal_mul,←Complex.ofReal_div,Complex.ofReal_re]
  have he : (∑' p, K p) = ((∑' p, (K p).re : ℝ):ℂ) := by
    rw [Complex.ofReal_tsum]
    exact tsum_congr hK
  simp only [actualWpFullHeatOrbital,dite_eq_left hs]
  change (∑' p, K p) = (((∑' p, K p)).re:ℂ)
  rw [he,Complex.ofReal_re]

/-- The initial Mellin integral of the true regularized heat with its
genuine constant mode removed. Its convergence domain is proved below. -/
def actualWpGeometricMellinIntegral {g n : ℕ} (X : G.Moduli g n (fun _=>0)) (w : ℂ) : ℂ :=
    (Complex.Gamma w)⁻¹ * ∫ t in Ioi (0:ℝ),
      (t:ℂ)^(w-1)*(actualWpRegularizedHeat W hGraph E hE X (t:ℂ)-1)

/-- The original weighted time integral converges on Re(w)>1, and its
literal plane and orbital split has the one constant-mode term 1/w. -/
theorem actual_wp_geometric_mellin_initial {g n : ℕ} (hs : WP.Stable g n)
    (X : G.Moduli g n (fun _=>0)) (w : ℂ) (hw : 1<w.re) :
    IntegrableOn (fun t : ℝ => (t:ℂ)^(w-1)*(actualWpRegularizedHeat W hGraph E hE X (t:ℂ)-1)) (Ioi 0) ∧
      actualWpGeometricMellinIntegral W hGraph E hE X w =
        (surfaceArea g n:ℂ) * ((Complex.Gamma w)⁻¹ * ∫ t in Ioi (0:ℝ),
          (t:ℂ)^(w-1)*hyperbolicPlaneHeatDensity (t:ℂ)) +
        (w*orientedOrbitalHeatMellin (sourceLift W g n hs X).group w-1)/Complex.Gamma (1+w) := by
  let k (t : ℝ) := (t:ℂ)^(w-1)
  let p (t : ℝ) := k t * hyperbolicPlaneHeatDensity (t:ℂ)
  let o (t : ℝ) := k t * (actualWpFullHeatOrbital W X (t:ℂ)-1)
  let o₀ (t : ℝ) := k t * ((actualWpFullHeatOrbital W X (t:ℂ)).re:ℂ)
  let o₁ (t : ℝ) := k t * ((((actualWpFullHeatOrbital W X (t:ℂ)).re-1):ℝ):ℂ)
  let r (t : ℝ) := k t * (actualWpRegularizedHeat W hGraph E hE X (t:ℂ)-1)
  let area : ℂ := (surfaceArea g n:ℂ)
  let J := orientedOrbitalHeatMellin (sourceLift W g n hs X).group
  have hp : IntegrableOn p (Ioi (0:ℝ)) := plane_heat_mellin_integrable w hw
  obtain ⟨hI₀,hI₁⟩ := actual_wp_orbital_heat_mellin_integrable W hGraph E hE hs X w
  obtain ⟨hkInt,hk⟩ := small_time_cpow_integral w hw
  have hI₀' : IntegrableOn o₀ (Ioc (0:ℝ) 1) :=
    (integrableOn_Ioc_iff_integrableOn_Ioo (μ:=volume) (f:=o₀) (a:=0) (b:=1)).mpr hI₀
  have hLow (t : ℝ) (ht : t ∈ Ioc (0:ℝ) 1) : o₀ t-k t = o t := by
    dsimp only [o₀,k,o]
    rw [←actual_wp_full_heat_orbital_ofReal W hs X t ht.1, mul_sub, mul_one]
  have hHigh (t : ℝ) (ht : t ∈ Ioi (1:ℝ)) : o₁ t = o t := by
    have ht₀ : 0<t := zero_lt_one.trans ht
    dsimp only [o₁,k,o]
    rw [Complex.ofReal_sub,Complex.ofReal_one,←actual_wp_full_heat_orbital_ofReal W hs X t ht₀]
  have hLowI : IntegrableOn o (Ioc (0:ℝ) 1) :=
    (hI₀'.sub hkInt).congr_fun hLow measurableSet_Ioc
  have hHighI : IntegrableOn o (Ioi (1:ℝ)) :=
    hI₁.congr_fun hHigh measurableSet_Ioi
  have hOI : IntegrableOn o (Ioi (0:ℝ)) := by
    rw [←Ioc_union_Ioi_eq_Ioi zero_le_one]
    exact hLowI.union hHighI
  have hOJ : (∫ t in Ioi (0:ℝ), o t) = J w-w⁻¹ := by
    rw [←Ioc_union_Ioi_eq_Ioi zero_le_one, setIntegral_union Ioc_disjoint_Ioi_same
      measurableSet_Ioi hLowI hHighI]
    rw [←setIntegral_congr_fun measurableSet_Ioc hLow, integral_sub hI₀' hkInt,
      ←setIntegral_congr_fun measurableSet_Ioi hHigh, hk, integral_Ioc_eq_integral_Ioo,
      show J w = (∫ t in Ioo (0:ℝ) 1, o₀ t) + ∫ t in Ioi (1:ℝ), o₁ t from
        actual_wp_orbital_heat_mellin_eq W hs X w]
    ring
  have hR (t : ℝ) (ht : t ∈ Ioi (0:ℝ)) : area*p t+o t = r t := by
    dsimp only [r,k,p,o]
    rw [actual_wp_regularized_heat_identity W hGraph E hE hs X _ (by rw [Complex.ofReal_re]; exact mem_Ioi.mp ht)]
    change area*((t:ℂ)^(w-1)*hyperbolicPlaneHeatDensity (t:ℂ)) +
      (t:ℂ)^(w-1)*(actualWpFullHeatOrbital W X (t:ℂ)-1) =
      (t:ℂ)^(w-1)*(area*hyperbolicPlaneHeatDensity (t:ℂ)+actualWpFullHeatOrbital W X (t:ℂ)-1)
    ring
  have hInt : IntegrableOn (fun t => area*p t+o t) (Ioi (0:ℝ)) := (hp.const_mul area).add hOI
  refine ⟨hInt.congr_fun hR measurableSet_Ioi,?_⟩
  change (Complex.Gamma w)⁻¹*(∫ t in Ioi (0:ℝ), r t) =
    area*((Complex.Gamma w)⁻¹*(∫ t in Ioi (0:ℝ), p t)) + (w*J w-1)/Complex.Gamma (1+w)
  rw [←setIntegral_congr_fun measurableSet_Ioi hR, integral_add (hp.const_mul area) hOI,
    integral_const_mul,hOJ,mul_add,orbital_high_mellin_correction w (J w) hw]
  ring

/-- The domain of the registered continuation of the literal plane term. -/
def geometricMellinDomain : Set ℂ := Classical.choose hyperbolic_plane_mellin_density

private theorem geometricMellinDomain_spec :
    IsOpen geometricMellinDomain ∧ IsPreconnected geometricMellinDomain ∧
      (0:ℂ) ∈ geometricMellinDomain ∧ (1:ℂ) ∉ geometricMellinDomain ∧
      {w : ℂ | 1 < w.re} ⊆ geometricMellinDomain ∧
      ∃ ζ : ℂ → ℂ, DifferentiableOn ℂ ζ geometricMellinDomain ∧
        (∀ w : ℂ, 1<w.re →
          ζ w = (Complex.Gamma w)⁻¹ * ∫ t in Ioi (0:ℝ), (t:ℂ)^(w-1)*hyperbolicPlaneHeatDensity t) ∧
        -(deriv ζ 0).re = hyperbolicPlaneDeterminantDensity :=
  Classical.choose_spec hyperbolic_plane_mellin_density

/-- Continuation of the actual plane heat integral, with its registered
normalization at zero. -/
def geometricPlaneMellin : ℂ → ℂ := Classical.choose geometricMellinDomain_spec.2.2.2.2.2

theorem geometric_plane_mellin_properties :
    DifferentiableOn ℂ geometricPlaneMellin geometricMellinDomain ∧
      (∀ w : ℂ, 1<w.re →
        geometricPlaneMellin w =
          (Complex.Gamma w)⁻¹ * ∫ t in Ioi (0:ℝ), (t:ℂ)^(w-1)*hyperbolicPlaneHeatDensity t) ∧
      -(deriv geometricPlaneMellin 0).re = hyperbolicPlaneDeterminantDensity :=
  Classical.choose_spec geometricMellinDomain_spec.2.2.2.2.2

/-- The actual continuation on the domain of the plane term. The entire
orbital term includes the exact subtraction of the constant mode. -/
def actualWpGeometricMellinContinuation {g n : ℕ}
    (X : G.Moduli g n (fun _=>0)) (w : ℂ) : ℂ :=
  if hs : WP.Stable g n then
    (surfaceArea g n:ℂ)*geometricPlaneMellin w +
      (w*orientedOrbitalHeatMellin (sourceLift W g n hs X).group w-1)/Complex.Gamma (1+w)
  else 0

/-- The log determinant uses the derivative of the continuation of (19.16),
with the original regularized heat and zero mode in its initial domain. -/
def actualWpGeometricLogDeterminant {g n : ℕ} (X : G.Moduli g n (fun _=>0)) : ℝ :=
  -(deriv (actualWpGeometricMellinContinuation W X) 0).re

/-- The actual geometric Mellin is holomorphic on a connected open domain
containing the original half-plane and zero, and has exactly the original
area-and-orbit continuation formula. -/
theorem actual_wp_geometric_mellin_continuation {g n : ℕ} (hs : WP.Stable g n)
    (X : G.Moduli g n (fun _=>0)) :
    IsOpen geometricMellinDomain ∧ IsPreconnected geometricMellinDomain ∧
      (0:ℂ) ∈ geometricMellinDomain ∧ (1:ℂ) ∉ geometricMellinDomain ∧
      {w : ℂ | 1 < w.re} ⊆ geometricMellinDomain ∧
      DifferentiableOn ℂ (actualWpGeometricMellinContinuation W X) geometricMellinDomain ∧
      ∀ w : ℂ, 1<w.re →
        actualWpGeometricMellinContinuation W X w = actualWpGeometricMellinIntegral W hGraph E hE X w := by
  obtain ⟨hOpen,hConn,hZero,hOne,hIncl,_⟩ := geometricMellinDomain_spec
  obtain ⟨hPlane,hOrig,_⟩ := geometric_plane_mellin_properties
  obtain ⟨hEntire,_⟩ := actual_wp_orbital_heat_mellin_entire W hGraph E hE hs X
  let J := orientedOrbitalHeatMellin (sourceLift W g n hs X).group
  have hJ : Differentiable ℂ J := fun w => (hEntire w).differentiableAt
  have hInv : Differentiable ℂ (fun w : ℂ => (Complex.Gamma (1+w))⁻¹) :=
    Complex.differentiable_one_div_Gamma.comp (differentiable_id.const_add 1)
  have hCorrection : Differentiable ℂ (fun w : ℂ => (w*J w-1)/Complex.Gamma (1+w)) := by
    simp only [div_eq_mul_inv]
    exact ((differentiable_id.mul hJ).sub_const 1).mul hInv
  refine ⟨hOpen,hConn,hZero,hOne,hIncl,?_,?_⟩
  · have hEq : actualWpGeometricMellinContinuation W X =
        fun w => (surfaceArea g n:ℂ)*geometricPlaneMellin w+(w*J w-1)/Complex.Gamma (1+w) := by
      funext w
      simp only [actualWpGeometricMellinContinuation,dite_eq_left hs,J]
    rw [hEq]
    exact (hPlane.const_mul (surfaceArea g n:ℂ)).add hCorrection.differentiableOn
  · intro w hw
    simp only [actualWpGeometricMellinContinuation,dite_eq_left hs]
    rw [hOrig w hw]
    exact (actual_wp_geometric_mellin_initial W hGraph E hE hs X w hw).2.symm

include hGraph E hE in
/-- The exact original single-surface determinant normalization in V.5. -/
theorem actual_wp_geometric_log_determinant_eq {g n : ℕ} (hs : WP.Stable g n)
    (X : G.Moduli g n (fun _=>0)) :
    actualWpGeometricLogDeterminant W X =
      surfaceArea g n*hyperbolicPlaneDeterminantDensity +
        Real.log (deriv (actualWpSelbergLocalAnalytic W X) 1).re := by
  let J := orientedOrbitalHeatMellin (sourceLift W g n hs X).group
  obtain ⟨hJ,hJ₀⟩ := actual_wp_orbital_heat_mellin_analytic_zero W hGraph E hE hs X
  obtain ⟨hP,_,hDer⟩ := geometric_plane_mellin_properties
  have hP₀ := hP.differentiableAt
    (geometricMellinDomain_spec.1.mem_nhds geometricMellinDomain_spec.2.2.1)
  have hSelberg := (actual_wp_selberg_derivative_log W hGraph E hE hs X).2
  have hEq : actualWpGeometricMellinContinuation W X =
      fun w => (surfaceArea g n:ℂ)*geometricPlaneMellin w+(w*J w-1)/Complex.Gamma (1+w) := by
    funext w
    simp only [actualWpGeometricMellinContinuation,dite_eq_left hs,J]
  have hz : J 0 = Complex.ofReal (actualWpOrbitalHeatIntegral W X) := hJ₀
  rw [actualWpGeometricLogDeterminant,hEq,
    geometric_mellin_derivative_normalization J geometricPlaneMellin hJ.differentiableAt hP₀ hDer,
    hz,Complex.ofReal_re,hSelberg]
  ring

end WP.V5.Stage1.RegularizedHeat
