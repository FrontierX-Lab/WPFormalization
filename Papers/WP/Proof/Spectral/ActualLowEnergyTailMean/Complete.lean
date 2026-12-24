import Papers.WP.Proof.Spectral.ActualLowEnergyTailMean.Mean
import Papers.WP.Proof.Geometry.ActualUniformInjectivity.Global

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
namespace WP.V5.Spectral.ActualLowMean
open WP WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open WP.V5.Spectral.ModifiedArea WP.V5.Spectral.ShortCollarSelection WP.V5.Spectral.InverseShort
open WP.V5.Spectral.FilledWeightCocycle WP.V5.Geometry.ConformalNormal
open WP.V5.Spectral.FullMultiplicity WP.V5.AmbientSpectral
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Wrappers
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal BigOperators
variable {P:PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
 {H:HyperbolicCurveGeometry.{u,v,w} G}
 (Top:MulticurveTopology.{u,v,w,z} G H) (A:AmbientRealization H)
 (AC:AmbientCurveCompatibility A Top) (B:SourceBundle A AC.complete_domain) (W:ClassicalWPSource B)
 (hGraph:SourceGraphCertificates W) (S:SpectralGeometry H) (RH:AmbientSpectralRealization A S)

variable (MI:MirzakhaniIntegration G H Top) (Slices:ClassicalBorderedSlices W)
 (M:HuangBorderedModuliFamily.{u,v,w} G) (N:NativeBorderedFamilySource Slices M)

include S RH MI Slices M N

/-- Original appO eq:low-energy-tail on the literal SAME actual operator,
ALL source genera and n-large g<=alpha*n. Actual geometry/injectivity,
complete positive multiplicity, Borel count and real integrability are
proved inputs to the assembly; NO hTail/hInj/area-mean/result field remains.
Only the normal classical WP/MI/bordered/spectral source parameters stay. -/
theorem actual_uniform_low_energy_tail :
    ∃t0:ℝ,0 < t0 ∧ t0 < 1/4 ∧ ∀alpha:ℝ,0 < alpha→∃C:ℝ,0 < C ∧∃n0:ℕ,
      ∀(g n:ℕ)(hs:Stable g n),(g:ℝ) ≤ alpha*(n:ℝ)→n0 ≤ n→∀t:ℝ,0 < t→t ≤ t0→
        Measurable (fun X:G.Moduli g n (fun _=>0)=>
          ActualOperator.lowEnergyMeasure (sourceLift W g n hs X).group (hGraph g n hs X) {e|e.val ≤ t}) ∧
        Integrable (fun X:G.Moduli g n (fun _=>0)=>
          (ActualOperator.lowEnergyMeasure (sourceLift W g n hs X).group (hGraph g n hs X) {e|e.val ≤ t}).toReal)
          (wpProbability G g n) ∧
        (∫X:G.Moduli g n (fun _=>0),
          (ActualOperator.lowEnergyMeasure (sourceLift W g n hs X).group (hGraph g n hs X) {e|e.val ≤ t}).toReal
          ∂wpProbability G g n)≤C*(n:ℝ)*Real.sqrt t ∧
        (∫⁻X:G.Moduli g n (fun _=>0),
          ActualOperator.lowEnergyMeasure (sourceLift W g n hs X).group (hGraph g n hs X) {e|e.val ≤ t}
          ∂wpProbability G g n)≤ENNReal.ofReal (C*(n:ℝ)*Real.sqrt t) := by
  obtain ⟨eps,heps,hInj⟩:=WP.V5.Spectral.UniformInjectivity.actual_uniform_global_injectivity
  exact actual_low_tail_mean_of_uniform_injectivity Top A AC B W hGraph S RH MI Slices M N eps heps hInj
end WP.V5.Spectral.ActualLowMean
