import Papers.WP.Proof.Spectral.Huang.PhysicalLimitFamily.Family
import Mathlib.Topology.Sequences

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

/-- The actual expected L1 error for one physical Cc statistic. -/
def energyError (S:SpectralGeometry H)(F:C_c(ActualOperator.LowEnergy,ℝ))
    (g n:ℕ)(m:ℝ) : ℝ:=
  ∫X:G.Moduli g n (fun _=>0),|sourceEnergyStatistic S X F/(g:ℝ)-m| ∂wpProbability G g n

lemma floor_density_error (lam:PositiveDensity)(g:ℕ)(hg:0 < g) :
    |((⌊lam.val*(g:ℝ)⌋₊:ℕ):ℝ)/(g:ℝ)-lam.val| ≤ 1/(g:ℝ) := by
  have hgp:0 < (g:ℝ):=by exact_mod_cast hg
  have hnon:0 ≤ lam.val*(g:ℝ):=mul_nonneg lam.property.le hgp.le
  have hlo:=Nat.floor_le hnon
  have hup:=Nat.lt_floor_add_one (lam.val*(g:ℝ))
  have hb:|((⌊lam.val*(g:ℝ)⌋₊:ℕ):ℝ)-lam.val*(g:ℝ)| ≤ 1:=by
    rw [abs_le]
    constructor <;> linarith
  rw [show ((⌊lam.val*(g:ℝ)⌋₊:ℕ):ℝ)/(g:ℝ)-lam.val=
    (((⌊lam.val*(g:ℝ)⌋₊:ℕ):ℝ)-lam.val*(g:ℝ))/(g:ℝ) by field_simp]
  rw [abs_div,abs_of_pos hgp]
  exact div_le_div_of_nonneg_right hb hgp.le

/-- Varying positive densities and unbounded genera give a genuine
varying-density integer cusp sequence, with an explicit floor error. -/
lemma varying_floor_density_tendsto (lam:ℕ→PositiveDensity)(l:PositiveDensity)
    (hl:Tendsto lam atTop (𝓝 l))(gs:ℕ→ℕ)(hg:Tendsto gs atTop atTop)
    (hgp:∀i,0 < gs i) :
    Tendsto (fun i=>((⌊(lam i).val*(gs i:ℝ)⌋₊:ℕ):ℝ)/(gs i:ℝ)) atTop (𝓝 l.val) := by
  have hd:Tendsto (fun i=>((⌊(lam i).val*(gs i:ℝ)⌋₊:ℕ):ℝ)/(gs i:ℝ)-(lam i).val)
      atTop (𝓝 0):=by
    apply squeeze_zero_norm' (Eventually.of_forall (fun i=>?_))
      ((tendsto_natCast_atTop_atTop.comp hg).const_div_atTop 1)
    simpa only [Real.norm_eq_abs,Function.comp_def] using floor_density_error (lam i) (gs i) (hgp i)
  have h:=hd.add ((continuous_subtype_val.tendsto l).comp hl)
  simpa only [zero_add,sub_add_cancel,Function.comp_def] using h

/-- Continuity is forced by the TRUE all-sequence spectral limit, using a
diagonal choice of actual integer genus/cusp points. No uniform convergence
or continuity of an arbitrary measure family is supplied as a premise. -/
theorem physical_family_Cc_continuous (S:SpectralGeometry H)
    (nu:PositiveDensity→Measure ActualOperator.LowEnergy)(hnu:PhysicalFamilyProperty S nu)
    (F:C_c(ActualOperator.LowEnergy,ℝ)) :
    Continuous (fun lam:PositiveDensity=>∫e,F e ∂nu lam) := by
  classical
  apply SeqContinuous.continuous
  intro ls l hl
  let L:PositiveDensity→ℝ:=fun lam=>∫e,F e ∂nu lam
  have hex:∀j:ℕ,∃k:ℕ,j ≤ k ∧
      Integrable (fun X:G.Moduli (referenceGenus k) (referenceCusps (ls j) k) (fun _=>0)=>
        sourceEnergyStatistic S X F/(referenceGenus k:ℝ))
        (wpProbability G (referenceGenus k) (referenceCusps (ls j) k)) ∧
      energyError S F (referenceGenus k) (referenceCusps (ls j) k) (L (ls j)) <
        1/((j+1:ℕ):ℝ):=by
    intro j
    have h:=(hnu (ls j) referenceGenus (referenceCusps (ls j))
      referenceGenus_tendsto (reference_density_tendsto (ls j))).2.2 F
    have hsmall:∀ᶠ k in atTop,energyError S F (referenceGenus k) (referenceCusps (ls j) k)
        (L (ls j)) < 1/((j+1:ℕ):ℝ):=
      (tendsto_order.1 h.2).2 _ (by positivity)
    obtain ⟨k,hkj,hik,hsk⟩:=((eventually_ge_atTop j).and (h.1.and hsmall)).exists
    exact ⟨k,hkj,hik,hsk⟩
  choose k hk hI hE using hex
  have hkInf:Tendsto k atTop atTop:=tendsto_atTop_mono hk tendsto_id
  let gs:ℕ→ℕ:=fun j=>referenceGenus (k j)
  let ns:ℕ→ℕ:=fun j=>referenceCusps (ls j) (k j)
  have hg:Tendsto gs atTop atTop:=referenceGenus_tendsto.comp hkInf
  have hd:Tendsto (fun j=>(ns j:ℝ)/(gs j:ℝ)) atTop (𝓝 l.val):=
    varying_floor_density_tendsto ls l hl gs hg (fun j=>by dsimp only [gs,referenceGenus];omega)
  have hprob:=eventual_actual_wp_probability G gs ns hg l.val l.property hd
  have hlim:=((hnu l gs ns hg hd).2.2 F).2
  have hbound:∀ᶠ j in atTop,‖L (ls j)-L l‖ ≤
      1/((j+1:ℕ):ℝ)+energyError S F (gs j) (ns j) (L l):=by
    filter_upwards [hprob] with j hp
    let : IsProbabilityMeasure (wpProbability G (gs j) (ns j)):=hp
    have hdist:=integral_constant_distance_le (fun i=>wpProbability G (gs i) (ns i))
      (fun i X=>sourceEnergyStatistic S X F/(gs i:ℝ)) j (hI j) (L (ls j)) (L l)
    rw [Real.norm_eq_abs]
    apply hdist.trans
    change energyError S F (gs j) (ns j) (L (ls j))+energyError S F (gs j) (ns j) (L l) ≤ _
    have he:=hE j
    change energyError S F (gs j) (ns j) (L (ls j)) < _ at he
    linarith
  have hz:Tendsto (fun j=>L (ls j)-L l) atTop (𝓝 0):=by
    apply squeeze_zero_norm' hbound
    simpa only [add_zero,Function.comp_def,energyError,L] using
      ((tendsto_const_div_atTop_nhds_zero_nat 1).comp (tendsto_add_atTop_nat 1)).add hlim
  have h:=hz.add_const (L l)
  simpa only [zero_add,sub_add_cancel,Function.comp_def,L] using h

end WP.V5.Spectral.PhysicalFamily
