import Papers.WP.Proof.Spectral.Huang.PhysicalLimitFamily.Complete
import Papers.WP.Proof.Spectral.Huang.ActualNonsimpleL2.Full

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
namespace WP.V5.Spectral.ActualPhysicalFamily
open WP.External.ShortFillingGeometry WP.External.HyperbolicPacking
open WP WP.External WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource WP.V5.Task2.CriticalMoving
open WP.V5.Spectral.PositiveDensityLimit WP.V5.Spectral.PhysicalFamily
open MeasureTheory Set Filter
open scoped _root_.Topology CompactlySupported
variable {P:PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
  {H:HyperbolicCurveGeometry.{u,v,w} G}
  (A:HuangCarrierGeometry G H)
  (B:SourceBundle A.ambient A.complete_domain)(W:ClassicalWPSource B)
  (D:ClassicalBorderedWPSource W A.bordered)
  (Top:MulticurveTopology.{u,v,w,z} G H)(MI:MirzakhaniIntegration G H Top)
  (AC:AmbientCurveCompatibility A.ambient Top)

include B W D Top MI AC

/-- The precise old internal orbital reduction target now has a TRUE OWN
supplier from actual full orbital L1. The SAME M is A.bordered and its native
source is supplied by the normal D, with no desired orbital field consumed. -/
theorem actual_orbital_l1_supplier (gs ns:ℕ→ℕ) (hg:Tendsto gs atTop atTop)
    (lam:ℝ) (hlam:0<lam)
    (hd:Tendsto (fun i=>(ns i:ℝ)/(gs i:ℝ)) atTop (𝓝 lam)):
    actualOrbitalL1Target G H A gs ns lam:=by
  intro f T B0 _hT hsm hf
  exact (WP.V5.NonsimpleL2.original_full_orbital_l1 H Top MI A.ambient AC B W
    D.slices A.bordered D.native gs ns hg lam hlam hd f T B0 hf hsm).2

/-- The unique actual full-multiplicity physical Radon family, now WITHOUT
an orbital-L1, positivity, limit, law or covariance premise. All ordinary
SAME-source geometric/spectral normal parameters remain explicit. -/
theorem actual_physical_family_vague_continuous_uniform_complete
    (S:SpectralGeometry H)(RH:HuangSpectralRealization G H A S)
    (hGraph:Wrappers.SourceGraphCertificates W)(b:HuangBump):
    ∃!nu:PositiveDensity→WP.Probability.LocallyFiniteRadonMeasure ActualOperator.LowEnergy,
      Continuous nu ∧ ActualFamilyProperty A B W hGraph nu ∧
      ∀(F:C_c(ActualOperator.LowEnergy,ℝ))(K:Set PositiveDensity),IsCompact K→
        ∀eps:ℝ,0<eps→∃N:ℕ,3≤N ∧∀g:ℕ,N≤g→∀n:ℕ,∀hs:WP.Stable g n,
          ∀lam∈K,(n:ℝ)/(g:ℝ)=lam.val→
          (∫X:G.Moduli g n (fun _=>0),
            |(∫e,F e ∂ActualOperator.lowEnergyMeasure (Wrappers.sourceLift W g n hs X).group
              (hGraph g n hs X))/(g:ℝ)-(∫e,F e ∂(nu lam).toMeasure)|
              ∂wpProbability G g n)<eps:=by
  exact actual_physical_family_vague_continuous_uniform A S RH B W hGraph D
    (fun gs ns hg lam hlam hd=>actual_orbital_l1_supplier A B W D Top MI AC gs ns hg lam hlam hd) b

end WP.V5.Spectral.ActualPhysicalFamily
