import Papers.WP.Proof.Spectral.Huang.AmbientFullMultiplicity.Measure
import Papers.WP.Proof.Spectral.Huang.AmbientPhysical.Physical

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
namespace WP.V5.AmbientMultiplicity
open WP WP.External WP.V5.Spectral WP.V5.AmbientSpectral
open WP.V5.Local.WPSource WP.V5.Local.BorderedSource WP.V5.Local.Joint
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open CriticalCountProof CriticalMeanProof SharpFirstMoment CuspDominated PhysicalEnergy
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.PartialSpectral
open WP.V5.Task2.CriticalMoving.Wrappers MeasureTheory Set Filter
open scoped _root_.Topology
/-- Actual normal-source closed-graph/full-positive-multiplicity consumer.
The SAME witness is fixed by the original anchor in the preceding theorem. -/
theorem all_genus_full_multiplicity_measure
 {P:PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
 {H:HyperbolicCurveGeometry.{u,v,w} G}(A:AmbientRealization H) {hc:CompleteAmbient A}
 (B:SourceBundle A hc)(W:ClassicalWPSource B)
 (M:HuangBorderedModuliFamily.{u,v,w} G) (D:ClassicalBorderedWPSource W M)
 (Top:MulticurveTopology.{u,v,w,z} G H)(MI:MirzakhaniIntegration G H Top)
 (AC:AmbientCurveCompatibility A Top)
 (S:SpectralGeometry H)(RH:AmbientSpectralRealization A S)
    (hGraph : SourceGraphCertificates W) (b : HuangBump) :
    ∃! nu : Measure ActualOperator.LowEnergy, ∀ (gs ns : ℕ → ℕ),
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
                (ns i : ℝ) - (∫ e, F e ∂nu)| ∂wpProbability G (gs i) (ns i)) < eps := by
  obtain ⟨nu,⟨hnu,_hAnchor⟩,_hUnique⟩ := WP.V5.AmbientPhysical.all_genus_common_physical_measure
    A B W M D Top MI AC S RH b
  refine ⟨nu, ?_, ?_⟩
  · intro gs ns hn hr
    have h := hnu gs ns hn hr
    refine ⟨h.1, h.2.1, ?_⟩
    intro F
    obtain ⟨hI, hL⟩ := h.2.2 F
    constructor
    · filter_upwards [hI] with i hi hs
      simpa only [WP.V5.AmbientMultiplicity.actual_integral_eq_original_energy_statistic S A RH B W hGraph] using hi
    · intro eps heps
      filter_upwards [(tendsto_order.1 hL).2 eps heps] with i hi hs
      simpa only [WP.V5.AmbientMultiplicity.actual_integral_eq_original_energy_statistic S A RH B W hGraph] using hi
  · intro mu hmu
    let gs:ℕ→ℕ:=fun _=>0
    let ns:ℕ→ℕ:=fun i=>i+3
    have hn:Tendsto ns atTop atTop:=tendsto_add_atTop_nat 3
    have hr:Tendsto (fun i=>(gs i:ℝ)/(ns i:ℝ)) atTop (𝓝 0):=by
      simpa only [gs,Nat.cast_zero,zero_div] using
        (tendsto_const_nhds:Tendsto (fun _ : ℕ=>(0:ℝ)) atTop (𝓝 0))
    have hstable:∀i,WP.Stable (gs i) (ns i):=by intro i;dsimp only [gs,ns];unfold WP.Stable;omega
    have hp:∀ᶠi in atTop,IsProbabilityMeasure (wpProbability G (gs i) (ns i)):=
      Eventually.of_forall (fun i=>positive_cusps_probability G (gs i) (ns i) (hstable i)
        (by dsimp only [ns];omega))
    have h:=hmu gs ns hn hr
    have hm:CuspPhysicalLimitAt S gs ns mu:=by
      refine ⟨h.1,h.2.1,?_⟩
      intro F
      obtain ⟨hI,hL⟩:=h.2.2 F
      constructor
      · filter_upwards [hI] with i hi
        simpa only [WP.V5.AmbientMultiplicity.actual_integral_eq_original_energy_statistic S A RH B W hGraph]
          using hi (hstable i)
      · apply tendsto_order.mpr
        constructor
        · intro c hc
          exact Eventually.of_forall (fun i=>hc.trans_le (integral_nonneg (fun _=>abs_nonneg _)))
        · intro eps heps
          filter_upwards [hL eps heps] with i hi
          simpa only [WP.V5.AmbientMultiplicity.actual_integral_eq_original_energy_statistic S A RH B W hGraph]
            using hi (hstable i)
    exact cusp_physical_limit_unique S gs ns hp mu nu hm (hnu gs ns hn hr)



/-- Joint same-witness statement: the exact original source anchor and the
actual closed-operator full-multiplicity Cc-L1 formula hold for ONE measure. -/
theorem all_genus_joint_source_operator_measure
 {P:PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
 {H:HyperbolicCurveGeometry.{u,v,w} G}(A:AmbientRealization H) {hc:CompleteAmbient A}
 (B:SourceBundle A hc)(W:ClassicalWPSource B)
 (M:HuangBorderedModuliFamily.{u,v,w} G) (D:ClassicalBorderedWPSource W M)
 (Top:MulticurveTopology.{u,v,w,z} G H)(MI:MirzakhaniIntegration G H Top)
 (AC:AmbientCurveCompatibility A Top)
 (S:SpectralGeometry H)(RH:AmbientSpectralRealization A S)
    (hGraph : SourceGraphCertificates W) (b : HuangBump) :
    ∃! nu : Measure ActualOperator.LowEnergy,
      ((∀(gs ns:ℕ→ℕ), Tendsto ns atTop atTop →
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
                (ns i : ℝ) - (∫ e, F e ∂nu)| ∂wpProbability G (gs i) (ns i)) < eps) := by
  obtain ⟨nu,⟨hnu,hAnchor⟩,hUnique⟩ := WP.V5.AmbientPhysical.all_genus_common_physical_measure
    A B W M D Top MI AC S RH b
  refine ⟨nu,⟨⟨hnu,hAnchor⟩,?_⟩,?_⟩
  · intro gs ns hn hr
    have h:=hnu gs ns hn hr
    refine ⟨h.1,h.2.1,?_⟩
    intro F
    obtain ⟨hI,hL⟩:=h.2.2 F
    constructor
    · filter_upwards [hI] with i hi hs
      simpa only [actual_integral_eq_original_energy_statistic S A RH B W hGraph] using hi
    · intro eps heps
      filter_upwards [(tendsto_order.1 hL).2 eps heps] with i hi hs
      simpa only [actual_integral_eq_original_energy_statistic S A RH B W hGraph] using hi
  · intro mu hmu
    exact hUnique mu hmu.1

end WP.V5.AmbientMultiplicity
