import Papers.WP.Proof.Spectral.Huang.AmbientPositiveLowTail.Bounds

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
namespace WP.V5.Spectral.AmbientPositiveLowTail
open WP WP.External WP.V5.Spectral WP.V5.AmbientSpectral
open WP.V5.Local.WPSource WP.V5.Local.BorderedSource WP.V5.Local.Joint
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Wrappers
open PositiveDensityLimit PhysicalFamily AmbientPositive
open MeasureTheory Set Filter
open scoped _root_.Topology CompactlySupported

/-- The SAME actual continuous positive-density family keeps its full
physical Cc-L1 and Omega characterization, now with the original uniform
rescaled closed-prefix bound and no zero atoms. No family law/count is assumed. -/
theorem actual_positive_density_family_with_low_tail
    {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    {H : HyperbolicCurveGeometry.{u,v,w} G}
    (A : AmbientRealization H) {hc : CompleteAmbient A}
    (B : SourceBundle A hc) (W : ClassicalWPSource B)
    (S : SpectralGeometry H) (RH : AmbientSpectralRealization A S)
    (hGraph : SourceGraphCertificates W)
    (M : HuangBorderedModuliFamily.{u,v,w} G) (D : ClassicalBorderedWPSource W M)
    (Top : MulticurveTopology.{u,v,w,z} G H) (MI : MirzakhaniIntegration G H Top)
    (AC : AmbientCurveCompatibility A Top) (b : HuangBump) :
    ∃! nu : PositiveDensity → WP.Probability.LocallyFiniteRadonMeasure ActualOperator.LowEnergy,
      ((Continuous nu ∧ AmbientActualFamilyProperty A B W hGraph nu ∧
   ∀(F:C_c(ActualOperator.LowEnergy,ℝ))(K:Set PositiveDensity),IsCompact K→
     ∀eps:ℝ,0<eps→∃N:ℕ,3≤N ∧∀g:ℕ,N≤g→∀n:ℕ,∀hs:WP.Stable g n,
       ∀lam∈K,(n:ℝ)/(g:ℝ)=lam.val→
       (∫X:G.Moduli g n (fun _=>0),
         |(∫e,F e ∂ActualOperator.lowEnergyMeasure (Wrappers.sourceLift W g n hs X).group
           (hGraph g n hs X))/(g:ℝ)-(∫e,F e ∂(nu lam).toMeasure)|
         ∂wpProbability G g n)<eps) ∧ AmbientCharacterization M nu) ∧
      (∀ lam : PositiveDensity, (nu lam).toMeasure {e | e.val=0} = 0) ∧
      ∃ t0 : ℝ, 0 < t0 ∧ t0 < 1/4 ∧
        ∀ alpha : ℝ, 0 < alpha → ∃ C : ℝ, 0 < C ∧
          ∀ lam : PositiveDensity, 1/alpha ≤ lam.val →
            ∀ t : ℝ, 0 ≤ t → t ≤ t0 →
              ((ENNReal.ofReal lam.val)⁻¹ • (nu lam).toMeasure) {e | e.val ≤ t} ≤
                ENNReal.ofReal (C * Real.sqrt t) := by
  obtain ⟨nu,hnu,hUnique⟩ := actual_positive_density_with_characterization
    A B W S RH hGraph M D Top MI AC b
  obtain ⟨hzero,hprefix⟩ := positive_family_closed_prefix_and_zero_atoms
    A B W M D Top MI AC S RH hGraph nu hnu.1.2.1
  refine ⟨nu,⟨hnu,hzero,hprefix⟩,?_⟩
  intro mu hmu
  exact hUnique mu hmu.1

end WP.V5.Spectral.AmbientPositiveLowTail
