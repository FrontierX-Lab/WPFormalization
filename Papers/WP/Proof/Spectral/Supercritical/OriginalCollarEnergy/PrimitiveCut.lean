import Papers.WP.Proof.Geometry.ActualFiniteNeckDirichlet.ClosedGraphNeckEnergy
import Papers.WP.Proof.Geometry.ActualCutCollarSide.ActualFermiHalfCutDomain
import Papers.WP.Proof.Geometry.ActualPhysicalHalfCollarArea.ActualSmallCircumferenceCollarWidth

/-! Primitive simple/disjoint cut classes themselves supply the genuine
actual physical collar arrangement and SAME closed-graph neck energy. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal BigOperators Classical
namespace WP.V5.Stage1.OriginalCollarEnergy
open WP.V5.Stage1.FermiCollar WP.V5.Stage1.FermiCollar.ClassicalTargets
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut Axial Axial.Classification Axial.CyclicCoordinates
open WP.External.ShortLoopStraighteningGeometry
open FreeLoops WP.V5.Task2.CriticalMoving

variable (Gamma : Subgroup SL(2, ℝ)) [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]
    (F : Finset (Classes.Primitive Gamma))
    (hs : ∀c∈F,InjOn (OrbitSurface.projection Gamma ∘ (Classes.representative Gamma c).axis)
      (Ico 0 (Classes.length Gamma c)))
    (hd : ∀c∈F,∀d∈F,c≠d→Disjoint (Classes.trace Gamma c) (Classes.trace Gamma d))

include hs hd

/-- Full physical period and BOTH actual signed endpoints. Primitive loops,
actual lifts, pairwise collar disjointness and standard-width conditions
are all supplied internally from the original cut classes. -/
theorem actual_primitive_cut_collar_energy
    (b : ℝ) (hb : ∀c∈F,Classes.length Gamma c<b) (hsmall : b≤(2*Real.exp 1)⁻¹)
    (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph Gamma))
    (u : OrbitSurface Gamma→ℂ) (hu : ActualPDE.IsSmoothSquareIntegrable Gamma u) :
    (∑c : F,ENNReal.ofReal (conductance (Classes.length Gamma c.val)
      (physicalTrimmingRadius (Classes.length Gamma c.val) b)*
      ‖(∫theta,u (OrbitSurface.projection Gamma ((actualPrimitiveFermiChart Gamma c.val).symm
          (physicalTrimmingRadius (Classes.length Gamma c.val) b,theta)))∂circleMeasure)-
       (∫theta,u (OrbitSurface.projection Gamma ((actualPrimitiveFermiChart Gamma c.val).symm
          (-physicalTrimmingRadius (Classes.length Gamma c.val) b,theta)))∂circleMeasure)‖^2))≤
      WP.V5.DenseSpectral.ActualDualEnergy.energy Gamma hG (hu.2.toLp u) := by
  let rep:=fun c : F=>Classes.representative Gamma c.val
  let gamma:=fun c : F=>(deckEquiv Gamma).symm (rep c).deck
  have hdeck (c : F) : (rep c).deck=deckEquiv Gamma (gamma c) :=
    ((deckEquiv Gamma).apply_symm_apply (rep c).deck).symm
  have hhyper (c : F) : 2 < |Matrix.trace (gamma c : SL(2,ℝ)).val| :=
    representedAxis_hyperbolic Gamma (rep c) (gamma c) (hdeck c)
  have hperiod (c : F) : Classes.length Gamma c.val=translationLength (gamma c : SL(2,ℝ)) :=
    representedAxis_period_eq Gamma (rep c) (gamma c) (hdeck c)
  have haxes : Pairwise (fun c d : F=>Disjoint
      (OrbitSurface.projection Gamma '' range (hyperbolicAxis (gamma c) (hhyper c)))
      (OrbitSurface.projection Gamma '' range (hyperbolicAxis (gamma d) (hhyper d)))) := by
    intro c d hcd
    rw [←representedAxis_projected_trace_eq Gamma (rep c) (gamma c) (hhyper c) (hdeck c),
      ←representedAxis_projected_trace_eq Gamma (rep d) (gamma d) (hhyper d) (hdeck d)]
    exact hd c.val c.property d.val d.property (fun he=>hcd (Subtype.ext he))
  let R:=fun c : F=>physicalTrimmingRadius (Classes.length Gamma c.val) b
  have hR (c : F) : 0<R c:=physicalTrimmingRadius_pos _ b (Classes.length_pos Gamma c.val) (hb _ c.property)
  have hw (c : F) : R c≤Real.arsinh (1/Real.sinh (translationLength (gamma c : SL(2,ℝ))/2)) := by
    rw [←hperiod c]
    have hh:=physical_trimming_outer_unit_lt_standard _ b (Classes.length_pos Gamma c.val)
      (hb _ c.property) hsmall
    dsimp only [R]
    linarith only [hh]
  have hh:=actual_simple_necks_closed_graph_energy_bound Gamma hG u hu
    (fun c=>primitiveLoop Gamma (rep c))
    (fun c=>primitiveLoop_simple_of_period_inj Gamma (rep c) (hs _ c.property))
    (fun c=>primitiveLift Gamma (rep c)) (fun _ _=>rfl)
    gamma (fun c=>primitiveLift_endpoints Gamma (rep c)) hhyper haxes R hR hw
  have hcoords (c : F) (r theta : ℝ) :
      (actualPrimitiveFermiChart Gamma c.val).symm (r,theta)=
        conjugator (gamma c) (hhyper c) •fermiPoint r (translationLength (gamma c : SL(2,ℝ))*theta) := by
    apply (actualPrimitiveFermiChart Gamma c.val).injective
    rw [Homeomorph.apply_symm_apply]
    exact (axialFermiChart_frame (gamma c) (hhyper c) (r,theta)).symm
  have havg (c : F) (r : ℝ) :
      (∫theta,u (OrbitSurface.projection Gamma
        ((actualPrimitiveFermiChart Gamma c.val).symm (r,theta)))∂circleMeasure)=
      complexAngularAverage (complexConjugatedFermiPullback Gamma u
        (conjugator (gamma c) (hhyper c)) (translationLength (gamma c : SL(2,ℝ)))) r := by
    unfold complexAngularAverage complexConjugatedFermiPullback circleMeasure
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun theta=>congrArg
      (fun x=>u (OrbitSurface.projection Gamma x)) (hcoords c r theta))
  dsimp only at hh
  convert hh using 1
  apply Finset.sum_congr rfl
  intro c _
  simp only [havg,R,←hperiod c]

end WP.V5.Stage1.OriginalCollarEnergy
