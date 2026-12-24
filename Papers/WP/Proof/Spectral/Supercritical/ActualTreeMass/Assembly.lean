import Papers.WP.Proof.Spectral.Supercritical.ActualTreeMass.Disjoint
import Papers.WP.Proof.Geometry.ActualCutTrimmedMass.ActualFiniteTrimmedArea
import Papers.WP.Proof.Geometry.ActualFiniteNeckDirichlet.ClosedGraphNeckEnergy

/-! Finite actual collar assembly. Every local energy is integrated against
SAME quotient area; disjointness prevents a boundary-count factor. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 250000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal Classical BigOperators
namespace WP.V5.Stage1.ActualTreeMass
open WP.V5.Stage1.FermiCollar WP.V5.Stage1.FermiCollar.ClassicalTargets
open WP.V5.Stage1.PrimitiveFermiPeriodic
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut Axial Axial.Classification FreeLoops
open WP.V5.Task2.CriticalMoving

variable (Gamma : Subgroup SL(2,ℝ)) [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]

/-- Integrability is supplied by the actual smooth density on the compact
closed period rectangle containing the collar. -/
theorem actual_primitive_collar_density_integrable (c : Classes.Primitive Gamma) (b : ℝ)
    (u : OrbitSurface Gamma→ℂ)
    (hu : ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift Gamma u) UpperHalfPlane.upperHalfPlaneSet) :
    IntegrableOn (complexSurfaceGradientDensity Gamma u hu)
      (actualPrimitiveTrimmingCollar Gamma c b) (OrbitSurface.area Gamma) := by
  rw [actual_primitive_trimming_collar_eq_actualCollarImage]
  exact actualCollar_complex_density_integrable Gamma u hu _ _ _

variable (F : Finset (Classes.Primitive Gamma))
    (hs : ∀c∈F,InjOn (OrbitSurface.projection Gamma ∘ (Classes.representative Gamma c).axis)
      (Ico 0 (Classes.length Gamma c)))
    (hd : ∀c∈F,∀d∈F,c≠d→Disjoint (Classes.trace Gamma c) (Classes.trace Gamma d))
    (b : ℝ) (hb : ∀c∈F,Classes.length Gamma c<b) (hsmall : b≤(2*Real.exp 1)⁻¹)

include hs hd hb hsmall

/-- True finite disjoint-union integration, including the empty catalogue. -/
theorem actual_removed_collars_integral (f : OrbitSurface Gamma→ℝ)
    (hf : Integrable f (OrbitSurface.area Gamma)) :
    (∫x in actualRemovedCollars Gamma F b,f x∂OrbitSurface.area Gamma)=
      ∑c:F,∫x in actualPrimitiveTrimmingCollar Gamma c.val b,f x∂OrbitSurface.area Gamma := by
  have heq : actualRemovedCollars Gamma F b=⋃c:F,actualPrimitiveTrimmingCollar Gamma c.val b := by
    ext x
    simp only [actualRemovedCollars,mem_iUnion,Subtype.exists,exists_prop]
  rw [heq]
  exact integral_iUnion_fintype (fun c : F=>(actualPrimitiveTrimmingCollar_open Gamma c.val b).measurableSet)
    (actual_primitive_trimming_collars_disjoint Gamma F hs hd b hb hsmall) (fun _=>hf.integrableOn)

/-- The sum of local physical Dirichlet energies is bounded by the original
closed-graph energy, with coefficient one. -/
theorem actual_primitive_collar_energy_sum
    (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph Gamma))
    (u : OrbitSurface Gamma→ℂ) (hu : ActualPDE.IsSmoothSquareIntegrable Gamma u)
    (hE : WP.V5.DenseSpectral.ActualDualEnergy.energy Gamma hG (hu.2.toLp u)<⊤) :
    (∑c:F,∫x in actualPrimitiveTrimmingCollar Gamma c.val b,
      complexSurfaceGradientDensity Gamma u (hu.1.of_le (by simp)) x∂OrbitSurface.area Gamma)≤
      (WP.V5.DenseSpectral.ActualDualEnergy.energy Gamma hG (hu.2.toLp u)).toReal := by
  let d:=complexSurfaceGradientDensity Gamma u (hu.1.of_le (by simp))
  have hd0 (x) : 0≤d x:=complexSurfaceGradientDensity_nonneg Gamma u (hu.1.of_le (by simp)) x
  have hn : (∑c:F,ENNReal.ofReal (∫x in actualPrimitiveTrimmingCollar Gamma c.val b,
      d x∂OrbitSurface.area Gamma))≤WP.V5.DenseSpectral.ActualDualEnergy.energy Gamma hG (hu.2.toLp u) := by
    rw [actual_smooth_closed_energy_eq_surface_integral Gamma hG u hu]
    calc
      _ = ∑c:F,∫⁻x in actualPrimitiveTrimmingCollar Gamma c.val b,ENNReal.ofReal (d x)∂OrbitSurface.area Gamma := by
        apply Finset.sum_congr rfl
        intro c _
        exact ofReal_integral_eq_lintegral_ofReal
          (actual_primitive_collar_density_integrable Gamma c.val b u _)
          (Filter.Eventually.of_forall hd0)
      _ = ∫⁻x in ⋃c:F,actualPrimitiveTrimmingCollar Gamma c.val b,ENNReal.ofReal (d x)∂OrbitSurface.area Gamma := by
        rw [lintegral_iUnion (fun c : F=>(actualPrimitiveTrimmingCollar_open Gamma c.val b).measurableSet)
          (actual_primitive_trimming_collars_disjoint Gamma F hs hd b hb hsmall),tsum_fintype]
      _ ≤ _ := by
        simpa only [Measure.restrict_univ] using
          (lintegral_mono_set (μ:=OrbitSurface.area Gamma) (f:=fun x=>ENNReal.ofReal (d x))
            (subset_univ (⋃c:F,actualPrimitiveTrimmingCollar Gamma c.val b)))
  have ht:=ENNReal.toReal_mono hE.ne hn
  rw [ENNReal.toReal_sum (fun _ _=>ENNReal.ofReal_ne_top)] at ht
  simpa only [ENNReal.toReal_ofReal (integral_nonneg hd0)] using ht

/-- Actual removed-collar mass, both endpoint observations and SAME actual
surface energy; all primitive/simplicity/disjointness inputs are geometric. -/
theorem actual_removed_collars_mass_bound
    (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph Gamma))
    (u : OrbitSurface Gamma→ℂ) (hu : ActualPDE.IsSmoothSquareIntegrable Gamma u)
    (hE : WP.V5.DenseSpectral.ActualDualEnergy.energy Gamma hG (hu.2.toLp u)<⊤) :
    (∫x in actualRemovedCollars Gamma F b,‖u x‖^2∂OrbitSurface.area Gamma)≤
      2*b*(∑c:F,((‖∫theta,u (OrbitSurface.projection Gamma ((actualPrimitiveFermiChart Gamma c.val).symm
        (physicalTrimmingRadius (Classes.length Gamma c.val) b,theta)))∂circleMeasure‖^2)+
        (‖∫theta,u (OrbitSurface.projection Gamma ((actualPrimitiveFermiChart Gamma c.val).symm
          (-physicalTrimmingRadius (Classes.length Gamma c.val) b,theta)))∂circleMeasure‖^2)))+
      8*(WP.V5.DenseSpectral.ActualDualEnergy.energy Gamma hG (hu.2.toLp u)).toReal := by
  rw [actual_removed_collars_integral Gamma F hs hd b hb hsmall _ hu.2.norm.integrable_sq]
  have hsum:=Finset.sum_le_sum (s:=Finset.univ) (fun (c : F) _=>
    actual_primitive_trimming_collar_mass Gamma c.val (hs c.val c.property) b (hb c.val c.property)
      hsmall u (hu.1.of_le (by simp)))
  have he:=actual_primitive_collar_energy_sum Gamma F hs hd b hb hsmall hG u hu hE
  simp only [Finset.sum_add_distrib,←Finset.mul_sum] at hsum
  exact hsum.trans (by rw [Finset.sum_add_distrib]; linarith only [he])

end WP.V5.Stage1.ActualTreeMass
