import Papers.WP.Proof.Spectral.Huang.AmbientZeroAtom.Limit

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
namespace WP.V5.AmbientZeroAtom
open WP WP.External WP.V5.Spectral WP.V5.AmbientSpectral
open WP.V5.Local.WPSource WP.V5.Local.BorderedSource WP.V5.Local.Joint
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open CriticalCountProof CriticalMeanProof SharpFirstMoment CuspDominated PhysicalEnergy
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.PartialSpectral
open WP.V5.Task2.CriticalMoving.Wrappers MeasureTheory Set Filter
open scoped _root_.Topology
/-- ONE original physical cusp-limit measure before ALL genus/cusp
sequences, with the SAME anchor and actual closed-operator full multiplicities.
Its closed-prefix square-root bound and absence of a zero atom are supplied
from genuine all-genus low-tail means, with no hLaw/hCount input field. -/
theorem all_genus_joint_source_operator_measure_no_zero_atom
 {P:PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
 {H:HyperbolicCurveGeometry.{u,v,w} G}(A:AmbientRealization H) {hc:CompleteAmbient A}
 (B:SourceBundle A hc)(W:ClassicalWPSource B)
 (M:HuangBorderedModuliFamily.{u,v,w} G) (D:ClassicalBorderedWPSource W M)
 (Top:MulticurveTopology.{u,v,w,z} G H)(MI:MirzakhaniIntegration G H Top)
 (AC:AmbientCurveCompatibility A Top)
 (S:SpectralGeometry H)(RH:AmbientSpectralRealization A S)
    (hGraph : SourceGraphCertificates W) (b : HuangBump) :
    ∃! nu : Measure ActualOperator.LowEnergy,
      (((∀(gs ns:ℕ→ℕ), Tendsto ns atTop atTop →
        Tendsto (fun i=>(gs i:ℝ)/(ns i:ℝ)) atTop (𝓝 0) →
        CuspPhysicalLimitAt S gs ns nu) ∧
       (∀nu0:Measure ActualOperator.LowEnergy,
        CuspPhysicalLimitAt S (fun i=>i+3) (fun i=>(i+3)^2) nu0 → nu=nu0)) ∧
      (∀ (gs ns : ℕ → ℕ),
      Tendsto ns atTop atTop →
      Tendsto (fun i => (gs i : ℝ) / (ns i : ℝ)) atTop (𝓝 0) →
      nu.Regular ∧ IsLocallyFiniteMeasure nu ∧
      ∀ F : CompactlySupportedContinuousMap ActualOperator.LowEnergy ℝ,
        (∀ᶠ i in atTop, ∀ hs : WP.Stable (gs i) (ns i),
          Integrable (fun X : G.Moduli (gs i) (ns i) (fun _ => 0) =>
            (∫ e, F e ∂ActualOperator.lowEnergyMeasure
              (sourceLift W (gs i) (ns i) hs X).group (hGraph (gs i) (ns i) hs X)) /
                (ns i : ℝ)) (wpProbability G (gs i) (ns i))) ∧
        ∀ eps : ℝ, 0 < eps → ∀ᶠ i in atTop, ∀ hs : WP.Stable (gs i) (ns i),
          (∫ X : G.Moduli (gs i) (ns i) (fun _ => 0),
            |(∫ e, F e ∂ActualOperator.lowEnergyMeasure
              (sourceLift W (gs i) (ns i) hs X).group (hGraph (gs i) (ns i) hs X)) /
                (ns i : ℝ) - (∫ e, F e ∂nu)| ∂wpProbability G (gs i) (ns i)) < eps)) ∧
      nu {e | e.val = 0} = 0 ∧
      ∃ C t0 : ℝ, 0 < C ∧ 0 < t0 ∧ t0 < 1/4 ∧
        ∀ t : ℝ, 0 ≤ t → t ≤ t0 →
          nu {e | e.val ≤ t} ≤ ENNReal.ofReal (C * Real.sqrt t) := by
  obtain ⟨nu,hnu,hUnique⟩ := WP.V5.AmbientMultiplicity.all_genus_joint_source_operator_measure
    A B W M D Top MI AC S RH hGraph b
  have hn : Tendsto (fun i : ℕ => i+3) atTop atTop := tendsto_add_atTop_nat 3
  have hr : Tendsto (fun i : ℕ => ((0:ℕ):ℝ) / ((i+3:ℕ):ℝ)) atTop (𝓝 0) := by
    simpa only [Nat.cast_zero,zero_div] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0:ℝ)) atTop (𝓝 0))
  obtain ⟨hzero,hprefix⟩ := source_limit_closed_prefix_and_zero_atom
    A B W M D Top MI AC S RH hGraph nu (hnu.1.1 (fun _=>0) (fun i=>i+3) hn hr)
  refine ⟨nu,⟨hnu,hzero,hprefix⟩,?_⟩
  intro mu hmu
  exact hUnique mu hmu.1

end WP.V5.AmbientZeroAtom
