import Papers.WP.Proof.Spectral.Huang.PhysicalLimitFamily.Continuity
import Papers.WP.Proof.Probability.V5RadonVague

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
namespace WP.V5.Spectral.PhysicalFamily
open WP.External WP.V5.Task2.CriticalMoving CriticalCountProof CriticalMeanProof
open PositiveDensityLimit PhysicalEnergy MeasureTheory Set Filter
open scoped _root_.Topology CompactlySupported
variable {P:PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
  {H:HyperbolicCurveGeometry.{u,v,w} G}

lemma energyError_change_center (S:SpectralGeometry H)(F:C_c(ActualOperator.LowEnergy,ℝ))
    (g n:ℕ)[IsProbabilityMeasure (wpProbability G g n)]
    (hI:Integrable (fun X:G.Moduli g n (fun _=>0)=>sourceEnergyStatistic S X F/(g:ℝ))
      (wpProbability G g n))(a b:ℝ) :
    energyError S F g n a ≤ energyError S F g n b+|b-a| := by
  have hib:Integrable (fun X:G.Moduli g n (fun _=>0)=>
      |sourceEnergyStatistic S X F/(g:ℝ)-b|) (wpProbability G g n):=by
    simpa only [Pi.sub_apply] using (hI.sub (integrable_const b)).abs
  calc
    _ ≤ ∫X:G.Moduli g n (fun _=>0),
        |sourceEnergyStatistic S X F/(g:ℝ)-b|+|b-a| ∂wpProbability G g n := by
      apply integral_mono (hI.sub (integrable_const a)).abs (hib.add (integrable_const _))
      intro X
      exact abs_sub_le _ _ _
    _ = _ := by
      rw [integral_add hib (integrable_const _)]
      simp only [integral_const,probReal_univ,one_smul,energyError]

/-- Uniform on EVERY compact positive-density set at the exact physical
ratio n/g. A compact subsequence plus the true arbitrary-sequence limit rules
out any violating sequence; no uniform error estimate is an input. -/
theorem physical_family_Cc_compact_uniform (S:SpectralGeometry H)
    (nu:PositiveDensity→Measure ActualOperator.LowEnergy)(hnu:PhysicalFamilyProperty S nu)
    (F:C_c(ActualOperator.LowEnergy,ℝ))(K:Set PositiveDensity)(hK:IsCompact K)
    (eps:ℝ)(heps:0 < eps) :
    ∃N:ℕ,3 ≤ N ∧ ∀g:ℕ,N ≤ g→∀n:ℕ,∀lam∈K,
      (n:ℝ)/(g:ℝ)=lam.val→energyError S F g n (∫e,F e ∂nu lam) < eps := by
  classical
  by_contra hnot
  have hex:∀j:ℕ,∃g:ℕ,max 3 j ≤ g ∧ ∃n:ℕ,∃lam:PositiveDensity,
      lam∈K ∧ (n:ℝ)/(g:ℝ)=lam.val ∧ eps ≤ energyError S F g n (∫e,F e ∂nu lam):=by
    intro j
    by_contra hn
    apply hnot
    refine ⟨max 3 j,le_max_left _ _,?_⟩
    intro g hg n lam hlam heq
    by_contra he
    exact hn ⟨g,hg,n,lam,hlam,heq,le_of_not_gt he⟩
  choose gs hgs ns ls hls heq hbad using hex
  have hg:Tendsto gs atTop atTop:=tendsto_atTop_mono
    (fun j=>(le_max_right 3 j).trans (hgs j)) tendsto_id
  obtain ⟨l,hl,phi,hphi,hlslim⟩:=hK.tendsto_subseq hls
  let g':ℕ→ℕ:=gs ∘ phi
  let n':ℕ→ℕ:=ns ∘ phi
  have hg':Tendsto g' atTop atTop:=hg.comp hphi.tendsto_atTop
  have hd':Tendsto (fun j=>(n' j:ℝ)/(g' j:ℝ)) atTop (𝓝 l.val):=by
    have hv:=(continuous_subtype_val.tendsto l).comp hlslim
    apply hv.congr
    intro j
    exact (heq (phi j)).symm
  have hprob:=eventual_actual_wp_probability G g' n' hg' l.val l.property hd'
  have hlim:=(hnu l g' n' hg' hd').2.2 F
  let L:PositiveDensity→ℝ:=fun lam=>∫e,F e ∂nu lam
  have hlc:Tendsto (fun j=>L (ls (phi j))) atTop (𝓝 (L l)):=
    (physical_family_Cc_continuous S nu hnu F).continuousAt.tendsto.comp hlslim
  have hdist:Tendsto (fun j=>|L l-L (ls (phi j))|) atTop (𝓝 0):=by
    have h:=(hlc.const_sub (L l)).abs
    simpa only [sub_self,abs_zero] using h
  have hbound:∀ᶠ j in atTop,energyError S F (g' j) (n' j) (L (ls (phi j))) ≤
      energyError S F (g' j) (n' j) (L l)+|L l-L (ls (phi j))|:=by
    filter_upwards [hprob,hlim.1] with j hp hi
    let : IsProbabilityMeasure (wpProbability G (g' j) (n' j)):=hp
    exact energyError_change_center S F _ _ hi _ _
  have hsmall:∀ᶠ j in atTop,
      energyError S F (g' j) (n' j) (L l)+|L l-L (ls (phi j))| < eps:=by
    have ht:Tendsto (fun j=>energyError S F (g' j) (n' j) (L l)+|L l-L (ls (phi j))|)
        atTop (𝓝 0):=by
      simpa only [zero_add,energyError,L] using hlim.2.add hdist
    exact (tendsto_order.1 ht).2 eps heps
  obtain ⟨j,hb,hs⟩:=(hbound.and hsmall).exists
  exact (not_lt_of_ge (hbad (phi j))) (lt_of_le_of_lt hb hs)

/-- The EXISTING Cc-induced Radon carrier, built from the produced physical
measure family. No new topology or weak substitute is introduced. -/
def radonFamily (S:SpectralGeometry H)(nu:PositiveDensity→Measure ActualOperator.LowEnergy)
    (hnu:PhysicalFamilyProperty S nu) :
    PositiveDensity→WP.Probability.LocallyFiniteRadonMeasure ActualOperator.LowEnergy :=
  fun lam=>⟨nu lam,
    (hnu lam referenceGenus (referenceCusps lam) referenceGenus_tendsto
      (reference_density_tendsto lam)).2.1,
    (hnu lam referenceGenus (referenceCusps lam) referenceGenus_tendsto
      (reference_density_tendsto lam)).1⟩

/-- Actual vague continuity in the project's existing Cc-induced topology. -/
theorem radonFamily_continuous (S:SpectralGeometry H)
    (nu:PositiveDensity→Measure ActualOperator.LowEnergy)(hnu:PhysicalFamilyProperty S nu) :
    Continuous (radonFamily S nu hnu) := by
  apply continuous_induced_rng.mpr
  apply continuous_pi
  intro F
  exact physical_family_Cc_continuous S nu hnu F

end WP.V5.Spectral.PhysicalFamily
