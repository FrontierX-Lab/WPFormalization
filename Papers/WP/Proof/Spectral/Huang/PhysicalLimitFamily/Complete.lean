import Papers.WP.Proof.Spectral.Huang.PhysicalLimitFamily.Uniform

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
namespace WP.V5.Spectral.PhysicalFamily
open WP.External WP.V5.Task2.CriticalMoving CriticalCountProof CriticalMeanProof
open PositiveDensityLimit PhysicalEnergy FullMultiplicity MeasureTheory Set Filter
open scoped _root_.Topology CompactlySupported
variable {P:PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
  {H:HyperbolicCurveGeometry.{u,v,w} G}
  (A:HuangCarrierGeometry G H)(S:SpectralGeometry H)
  (RH:HuangSpectralRealization G H A S)
  (B:WP.V5.Local.Joint.SourceBundle A.ambient A.complete_domain)
  (W:WP.V5.Local.WPSource.ClassicalWPSource B)
  (hGraph:Wrappers.SourceGraphCertificates W)

/-- Literal full-multiplicity spectral Cc L1 convergence along all admissible
sequences. Stable proofs are only eventual, and all are retained. This is an
OUTPUT property, not a field in a normal source interface. -/
def ActualFamilyProperty
    (nu:PositiveDensity→WP.Probability.LocallyFiniteRadonMeasure ActualOperator.LowEnergy) : Prop:=
  ∀(lam:PositiveDensity)(gs ns:ℕ→ℕ),Tendsto gs atTop atTop→
    Tendsto (fun i=>(ns i:ℝ)/(gs i:ℝ)) atTop (𝓝 lam.val)→
    ∀F:C_c(ActualOperator.LowEnergy,ℝ),
      (∀ᶠ i in atTop,∀hs:WP.Stable (gs i) (ns i),
        Integrable (fun X:G.Moduli (gs i) (ns i) (fun _=>0)=>
          (∫e,F e ∂ActualOperator.lowEnergyMeasure (Wrappers.sourceLift W (gs i) (ns i) hs X).group
            (hGraph (gs i) (ns i) hs X))/(gs i:ℝ)) (wpProbability G (gs i) (ns i))) ∧
      ∀eps:ℝ,0 < eps→∀ᶠ i in atTop,∀hs:WP.Stable (gs i) (ns i),
        (∫X:G.Moduli (gs i) (ns i) (fun _=>0),
          |(∫e,F e ∂ActualOperator.lowEnergyMeasure (Wrappers.sourceLift W (gs i) (ns i) hs X).group
            (hGraph (gs i) (ns i) hs X))/(gs i:ℝ)-(∫e,F e ∂(nu lam).toMeasure)|
          ∂wpProbability G (gs i) (ns i)) < eps

include RH
lemma sourceFamily_to_actualFamily
    (nu:PositiveDensity→WP.Probability.LocallyFiniteRadonMeasure ActualOperator.LowEnergy)
    (hnu:PhysicalFamilyProperty S (fun lam=>(nu lam).toMeasure)) :
    ActualFamilyProperty A B W hGraph nu := by
  intro lam gs ns hg hd F
  have h:=(hnu lam gs ns hg hd).2.2 F
  constructor
  · filter_upwards [h.1] with i hi hs
    simpa only [actual_integral_eq_original_energy_statistic S A RH B W hGraph] using hi
  · intro eps heps
    filter_upwards [(tendsto_order.1 h.2).2 eps heps] with i hi hs
    simpa only [actual_integral_eq_original_energy_statistic S A RH B W hGraph] using hi

lemma actualFamily_to_sourceFamily
    (nu:PositiveDensity→WP.Probability.LocallyFiniteRadonMeasure ActualOperator.LowEnergy)
    (hnu:ActualFamilyProperty A B W hGraph nu) :
    PhysicalFamilyProperty S (fun lam=>(nu lam).toMeasure) := by
  intro lam gs ns hg hd
  refine ⟨(nu lam).regular,(nu lam).locallyFinite,?_⟩
  intro F
  obtain ⟨hI,hL⟩:=hnu lam gs ns hg hd F
  have hstable:∀ᶠ i in atTop,WP.Stable (gs i) (ns i):=by
    filter_upwards [hg.eventually_ge_atTop 2] with i hi
    unfold WP.Stable
    omega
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

omit RH in
lemma radon_measure_ext (mu nu:WP.Probability.LocallyFiniteRadonMeasure ActualOperator.LowEnergy)
    (h:mu.toMeasure=nu.toMeasure) : mu=nu := by
  cases mu
  cases nu
  cases h
  rfl

/-- The actual multiplier-independent, sequence-independent physical Radon
family is vaguely continuous, and its TRUE spectral Cc L1 convergence is
uniform on every compact positive-density set. Only the exact upstream
orbital L1 theorem remains conditional; no wanted measure/positivity/UI/law
field or low-energy tail is assumed. Zero is retained in the carrier. -/
theorem actual_physical_family_vague_continuous_uniform
    (D:WP.V5.Local.BorderedSource.ClassicalBorderedWPSource W A.bordered)
    (hOrb:∀(gs ns:ℕ→ℕ),Tendsto gs atTop atTop→∀lam:ℝ,0 < lam→
      Tendsto (fun i=>(ns i:ℝ)/(gs i:ℝ)) atTop (𝓝 lam)→
        actualOrbitalL1Target G H A gs ns lam)(b:HuangBump) :
    ∃!nu:PositiveDensity→WP.Probability.LocallyFiniteRadonMeasure ActualOperator.LowEnergy,
      Continuous nu ∧ ActualFamilyProperty A B W hGraph nu ∧
      ∀(F:C_c(ActualOperator.LowEnergy,ℝ))(K:Set PositiveDensity),IsCompact K→
        ∀eps:ℝ,0 < eps→∃N:ℕ,3 ≤ N ∧∀g:ℕ,N ≤ g→∀n:ℕ,∀hs:WP.Stable g n,
          ∀lam∈K,(n:ℝ)/(g:ℝ)=lam.val→
          (∫X:G.Moduli g n (fun _=>0),
            |(∫e,F e ∂ActualOperator.lowEnergyMeasure (Wrappers.sourceLift W g n hs X).group
              (hGraph g n hs X))/(g:ℝ)-(∫e,F e ∂(nu lam).toMeasure)|
            ∂wpProbability G g n) < eps := by
  obtain ⟨nu,hnu,hUnique⟩:=physical_limit_family_exists G H A S RH B W D hOrb b
  let rho:=radonFamily S nu hnu
  have hrho:PhysicalFamilyProperty S (fun lam=>(rho lam).toMeasure):=hnu
  refine ⟨rho,⟨radonFamily_continuous S nu hnu,
    sourceFamily_to_actualFamily A S RH B W hGraph rho hrho,?_⟩,?_⟩
  · intro F K hK eps heps
    obtain ⟨N,hN,hbound⟩:=physical_family_Cc_compact_uniform S nu hnu F K hK eps heps
    refine ⟨N,hN,?_⟩
    intro g hg n hs lam hlam heq
    simpa only [actual_integral_eq_original_energy_statistic S A RH B W hGraph,energyError,rho,radonFamily] using
      hbound g hg n lam hlam heq
  · intro rho' hrho'
    have he:(fun lam=>(rho' lam).toMeasure)=nu:=
      hUnique _ (actualFamily_to_sourceFamily A S RH B W hGraph rho' hrho'.2.1)
    funext lam
    apply radon_measure_ext
    exact congrFun he lam

end WP.V5.Spectral.PhysicalFamily
