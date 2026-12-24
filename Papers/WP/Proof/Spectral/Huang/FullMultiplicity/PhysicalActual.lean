import Papers.WP.Proof.Spectral.Huang.FullMultiplicity.Integrals
import Papers.WP.Proof.Spectral.Huang.PhysicalEnergy.PhysicalMeasure

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
namespace WP.V5.Spectral.FullMultiplicity
open Set MeasureTheory Filter WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Joint
open WP.V5.Task2.CriticalMoving.PartialSpectral WP.V5.Task2.CriticalMoving.Wrappers
open WP.V5.Spectral.PhysicalEnergy WP.V5.Spectral.PositiveDensityLimit
open WP.V5.Spectral.CriticalCountProof WP.V5.Spectral.CriticalMeanProof
open scoped UpperHalfPlane MatrixGroups ENNReal _root_.Topology CompactlySupported
variable {P:WP.PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
  {H:HyperbolicCurveGeometry.{u,v,w} G}(S:SpectralGeometry H)

lemma sourceEnergyTerm_on_index {g n:ℕ}(X:G.Moduli g n (fun _=>0))
    (F:ActualOperator.LowEnergy→ℝ)(j:SubquarterIndex S X) :
    sourceEnergyTerm S X F j.val=F (indexEnergy S X j) := by
  rw [sourceEnergyTerm,indexEnergy_spec]
  change (if hE:0 < (indexEnergy S X j).val ∧ (indexEnergy S X j).val < 1/4 then
    F ⟨(indexEnergy S X j).val,hE.1.le,hE.2⟩ else 0)=F (indexEnergy S X j)
  rw [dite_eq_left (show 0 < (indexEnergy S X j).val ∧ (indexEnergy S X j).val < 1/4 from
    ⟨indexEnergy_positive S X j,(indexEnergy S X j).property.2⟩)]

lemma sourceEnergyTerm_support_subquarter {g n:ℕ}(X:G.Moduli g n (fun _=>0))
    (F:ActualOperator.LowEnergy→ℝ) :
    Function.support (sourceEnergyTerm S X F) ⊆
      {j:ℕ | ∃ell:ℝ,S.positiveEigenvalue X j=some ell ∧ ell < 1/4} := by
  intro j hj
  cases he:S.positiveEigenvalue X j with
  | none =>
      have hz:sourceEnergyTerm S X F j=0:=by simp only [sourceEnergyTerm,he]
      exact (hj hz).elim
  | some ell =>
      by_cases hquarter:ell < 1/4
      · exact ⟨ell,he,hquarter⟩
      · have hz:sourceEnergyTerm S X F j=0:=by simp only [sourceEnergyTerm,he,hquarter,and_false,dite_false]
        exact (hj hz).elim

variable (A:HuangCarrierGeometry G H)(RH:HuangSpectralRealization G H A S)
  (B:SourceBundle A.ambient A.complete_domain)(W:ClassicalWPSource B)
  (hGraph:SourceGraphCertificates W)
include RH

/-- Original S/RH physical statistic equals the integral against the SAME
actual closed-operator full-multiplicity measure. No zero eigenvalue is
inserted; tests themselves may have nonzero value at zero. -/
theorem actual_integral_eq_original_energy_statistic (g n:ℕ)(hs:WP.Stable g n)
    (X:G.Moduli g n (fun _=>0))(F:C_c(ActualOperator.LowEnergy,ℝ)) :
    (∫e,F e ∂ActualOperator.lowEnergyMeasure (sourceLift W g n hs X).group (hGraph g n hs X))=
      sourceEnergyStatistic S X F := by
  rw [actual_integral_eq_source_modes S A RH B W hGraph g n hs X F]
  calc
    _ = ∑'j:SubquarterIndex S X,sourceEnergyTerm S X F j.val :=
      tsum_congr (fun j=>(sourceEnergyTerm_on_index S X F j).symm)
    _ = sourceEnergyStatistic S X F :=
      tsum_subtype_eq_of_support_subset (sourceEnergyTerm_support_subquarter S X F)

/-- Literal actual positive low spectrum has a unique continuous compact
energy-test L1 limit. The sole paper-own upstream prerequisite is the precise
actual orbital L1 target; no spectrum, measure, mean or law is supplied as a
result field. Arbitrary finite initial prefixes are retained. -/
theorem actual_physical_energy_continuous_L1
    (D:WP.V5.Local.BorderedSource.ClassicalBorderedWPSource W A.bordered)
    (gs ns:ℕ→ℕ)(hg:Tendsto gs atTop atTop)(lam:ℝ)(hlam:0 < lam)
    (hdensity:Tendsto (fun i=>(ns i:ℝ)/(gs i:ℝ)) atTop (𝓝 lam))
    (hOrb:actualOrbitalL1Target G H A gs ns lam)(b:HuangBump) :
    ∃!nu:Measure ActualOperator.LowEnergy,nu.Regular ∧ IsLocallyFiniteMeasure nu ∧
      ∀F:C_c(ActualOperator.LowEnergy,ℝ),
        (∀ᶠ i in atTop,∀hs:WP.Stable (gs i) (ns i),
          Integrable (fun X:G.Moduli (gs i) (ns i) (fun _=>0)=>
            (∫e,F e ∂ActualOperator.lowEnergyMeasure (sourceLift W (gs i) (ns i) hs X).group
              (hGraph (gs i) (ns i) hs X))/(gs i:ℝ)) (wpProbability G (gs i) (ns i))) ∧
        ∀eps:ℝ,0 < eps→∀ᶠ i in atTop,∀hs:WP.Stable (gs i) (ns i),
          (∫X:G.Moduli (gs i) (ns i) (fun _=>0),
            |(∫e,F e ∂ActualOperator.lowEnergyMeasure (sourceLift W (gs i) (ns i) hs X).group
              (hGraph (gs i) (ns i) hs X))/(gs i:ℝ)-(∫e,F e ∂nu)|
            ∂wpProbability G (gs i) (ns i)) < eps := by
  obtain ⟨nu,hnu,hunique⟩:=source_physical_energy_continuous_L1 G H A S RH B W D
    gs ns hg lam hlam hdensity hOrb b
  have hstable:∀ᶠ i in atTop,WP.Stable (gs i) (ns i):=by
    have hgs:∀ᶠ i in atTop,2 ≤ gs i:=hg.eventually (eventually_ge_atTop 2)
    filter_upwards [hgs] with i hi
    unfold WP.Stable
    omega
  refine ⟨nu,⟨hnu.1,hnu.2.1,?_⟩,?_⟩
  · intro F
    obtain ⟨hI,hL⟩:=hnu.2.2 F
    constructor
    · filter_upwards [hI] with i hi hs
      simpa only [actual_integral_eq_original_energy_statistic S A RH B W hGraph] using hi
    · intro eps heps
      have he:=((tendsto_order.1 hL).2 eps heps)
      filter_upwards [he] with i hi hs
      simpa only [actual_integral_eq_original_energy_statistic S A RH B W hGraph] using hi
  · intro mu hmu
    apply hunique mu
    refine ⟨hmu.1,hmu.2.1,?_⟩
    intro F
    obtain ⟨hI,hL⟩:=hmu.2.2 F
    constructor
    · filter_upwards [hstable,hI] with i hs hi
      simpa only [actual_integral_eq_original_energy_statistic S A RH B W hGraph] using hi hs
    · apply tendsto_order.2
      constructor
      · intro c hc
        filter_upwards with i
        exact hc.trans_le (integral_nonneg (fun _=>abs_nonneg _))
      · intro eps heps
        filter_upwards [hstable,hL eps heps] with i hs hi
        simpa only [actual_integral_eq_original_energy_statistic S A RH B W hGraph] using hi hs

end WP.V5.Spectral.FullMultiplicity
