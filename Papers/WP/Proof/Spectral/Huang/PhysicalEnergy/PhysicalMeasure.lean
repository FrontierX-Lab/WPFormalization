import Papers.WP.Proof.Spectral.Huang.PhysicalEnergy.ContinuousTransfer
import Mathlib.Topology.TietzeExtension

/-! Pull the genuine multiplier limit back by the SAME physical energy
coordinate. Zero is INCLUDED. No endpoint atom is assumed absent. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency.types false
universe u v w
namespace WP.V5.Spectral.PhysicalEnergy
open WP.External WP.V5.Task2.CriticalMoving CriticalCountProof CriticalMeanProof
open PositiveDensityLimit PositiveDensityRadon MeasureTheory Set Filter TopologicalSpace
open scoped _root_.Topology CompactlySupported

def physicalMeasure (b : HuangBump) (mu : Measure AboveOne) : Measure ActualOperator.LowEnergy :=
  mu.comap (energyToAboveOne b)

lemma physicalMeasure_locally_finite (b : HuangBump) (mu : Measure AboveOne) [IsLocallyFiniteMeasure mu] :
    IsLocallyFiniteMeasure (physicalMeasure b mu) := by
  let : LocallyCompactSpace ActualOperator.LowEnergy :=
    (isLocallyClosed_Ico : IsLocallyClosed (Ico (0 : ℝ) (1/4))).locallyCompactSpace
  let : IsFiniteMeasureOnCompacts (physicalMeasure b mu) :=
    IsFiniteMeasureOnCompacts.comap' mu (energyToAboveOne_isClosedEmbedding b).continuous
      (energyToAboveOne_isClosedEmbedding b).measurableEmbedding
  infer_instance

lemma physicalMeasure_regular (b : HuangBump) (mu : Measure AboveOne) [IsLocallyFiniteMeasure mu] :
    (physicalMeasure b mu).Regular := by
  let : LocallyCompactSpace ActualOperator.LowEnergy :=
    (isLocallyClosed_Ico : IsLocallyClosed (Ico (0 : ℝ) (1/4))).locallyCompactSpace
  let : IsLocallyFiniteMeasure (physicalMeasure b mu) := physicalMeasure_locally_finite b mu
  infer_instance

lemma physicalMeasure_map (b : HuangBump) (mu : Measure AboveOne)
    (hsupport : mu {x : AboveOne | huangMultiplierA b<x.val}=0) :
    (physicalMeasure b mu).map (energyToAboveOne b)=mu := by
  rw [physicalMeasure,(energyToAboveOne_isClosedEmbedding b).measurableEmbedding.map_comap,
    energyToAboveOne_range]
  apply Measure.restrict_eq_self_of_ae_mem
  apply ae_iff.mpr
  simpa only [mem_ofPred_eq,not_le] using hsupport

lemma physicalMeasure_integral (b : HuangBump) (mu : Measure AboveOne)
    (hsupport : mu {x : AboveOne | huangMultiplierA b<x.val}=0) (f : AboveOne → ℝ) :
    (∫ E : ActualOperator.LowEnergy,f (energyToAboveOne b E) ∂physicalMeasure b mu)=∫ x,f x ∂mu := by
  have h := (energyToAboveOne_isClosedEmbedding b).measurableEmbedding.integral_map
    (μ:=physicalMeasure b mu) f
  rw [physicalMeasure_map b mu hsupport] at h
  exact h.symm

/-- Tietze plus one compact cutoff extends EVERY physical Cc test, including
nonzero value at E=0, to a genuine Cc test on the open multiplier ray. -/
lemma physical_continuous_test_extension (b : HuangBump)
    (F : C_c(ActualOperator.LowEnergy,ℝ)) :
    ∃ f : C_c(AboveOne,ℝ),∀ E : ActualOperator.LowEnergy,f (energyToAboveOne b E)=F E := by
  obtain ⟨g,hg⟩ := F.toContinuousMap.exists_extension (energyToAboveOne_isClosedEmbedding b)
  let K : Set ℝ := Subtype.val '' (energyToAboveOne b '' tsupport F)
  have hK : IsCompact K :=
    (F.hasCompactSupport.image (energyToAboveOne_isClosedEmbedding b).continuous).image continuous_subtype_val
  have hK1 : K⊆Ioi 1 := by
    rintro _ ⟨x,_hx,rfl⟩
    exact x.property
  obtain ⟨chi,_hchi,hone⟩ := compact_ray_smooth_unit_cutoff K hK hK1
  let f : C_c(AboveOne,ℝ) :=
    { toFun := fun x => chi x*g x
      continuous_toFun := (chi.continuous.comp continuous_subtype_val).mul g.continuous
      hasCompactSupport' := (smoothRestriction chi).hasCompactSupport.mul_right }
  refine ⟨f,?_⟩
  intro E
  have hgE : g (energyToAboveOne b E)=F E := congrArg (fun h : C(ActualOperator.LowEnergy,ℝ) => h E) hg
  change chi (energyToAboveOne b E)*g (energyToAboveOne b E)=F E
  rw [hgE]
  by_cases hE : E∈tsupport F
  · rw [hone _ ⟨energyToAboveOne b E,⟨E,hE,rfl⟩,rfl⟩,one_mul]
  · rw [image_eq_zero_of_notMem_tsupport hE,mul_zero]

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (S : SpectralGeometry H)

/-- The ORIGINAL positive-energy catalogue, now tested in physical energy.
This is still S/RH; the literal closed-operator multiplicity equality is a
separate OWN transport obligation, not hidden in this definition. -/
def sourceEnergyTerm {g n : ℕ} (X : G.Moduli g n (fun _ => 0))
    (F : ActualOperator.LowEnergy → ℝ) (j : ℕ) : ℝ :=
  match S.positiveEigenvalue X j with
  | none => 0
  | some E => if hE : 0<E ∧ E<1/4 then F ⟨E,hE.1.le,hE.2⟩ else 0

def sourceEnergyStatistic {g n : ℕ} (X : G.Moduli g n (fun _ => 0))
    (F : ActualOperator.LowEnergy → ℝ) : ℝ := ∑' j : ℕ,sourceEnergyTerm S X F j

lemma sourceEnergyStatistic_extension (b : HuangBump) {g n : ℕ}
    (X : G.Moduli g n (fun _ => 0)) (F : C_c(ActualOperator.LowEnergy,ℝ)) (f : C_c(AboveOne,ℝ))
    (hf : ∀ E : ActualOperator.LowEnergy,f (energyToAboveOne b E)=F E) :
    exceptionalStatistic S b X (rayZeroExtend f)=sourceEnergyStatistic S X F := by
  apply tsum_congr
  intro j
  unfold exceptionalTerm sourceEnergyTerm
  cases he : S.positiveEigenvalue X j with
  | none => rfl
  | some E =>
      change (if 0<E ∧ E<1/4 then rayZeroExtend f (exceptionalMultiplier b E) else 0)=
        (if hE : 0<E ∧ E<1/4 then F ⟨E,hE.1.le,hE.2⟩ else 0)
      split_ifs with hE
      · let e : ActualOperator.LowEnergy := ⟨E,hE.1.le,hE.2⟩
        calc
          _ = f (energyToAboveOne b e) := by
            rw [←energyToAboveOne_apply b e]
            exact rayZeroExtend_apply f _
          _ = _ := hf e
      · rfl

/-- ALL physical continuous compact tests, including nonzero value at zero,
have a unique positive Radon source-spectral L1 limit. The full closed-operator
multiplicity dictionary is separate; no actualLowEnergyMeasure equality is
assumed or claimed here. The original orbital L1 is the visible OWN input. -/
theorem source_physical_energy_continuous_L1 {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (H : HyperbolicCurveGeometry.{u,v,w} G)
    (A : HuangCarrierGeometry G H) (S : SpectralGeometry H) (RH : HuangSpectralRealization G H A S)
    (B : WP.V5.Local.Joint.SourceBundle A.ambient A.complete_domain)
    (W : WP.V5.Local.WPSource.ClassicalWPSource B)
    (D : WP.V5.Local.BorderedSource.ClassicalBorderedWPSource W A.bordered)
    (gs ns : ℕ → ℕ) (hg : Tendsto gs atTop atTop) (lam : ℝ) (hlam : 0<lam)
    (hdensity : Tendsto (fun i => (ns i : ℝ)/(gs i : ℝ)) atTop (𝓝 lam))
    (hOrb : actualOrbitalL1Target G H A gs ns lam) (b : HuangBump) :
    ∃! nu : Measure ActualOperator.LowEnergy,nu.Regular ∧ IsLocallyFiniteMeasure nu ∧
      ∀ F : C_c(ActualOperator.LowEnergy,ℝ),
        (∀ᶠ i in atTop,Integrable (fun X : G.Moduli (gs i) (ns i) (fun _ => 0) =>
          sourceEnergyStatistic S X F/(gs i : ℝ)) (wpProbability G (gs i) (ns i))) ∧
        Tendsto (fun i => ∫ X : G.Moduli (gs i) (ns i) (fun _ => 0),
          |sourceEnergyStatistic S X F/(gs i : ℝ)-(∫ E : ActualOperator.LowEnergy,F E ∂nu)|
          ∂wpProbability G (gs i) (ns i)) atTop (𝓝 0) := by
  obtain ⟨mu,hmu,_hmuUnique⟩ := source_actual_continuous_multiplier_radon_L1 G H A S RH B W D
    gs ns hg lam hlam hdensity hOrb b
  let : IsLocallyFiniteMeasure mu := hmu.2.1
  let nu := physicalMeasure b mu
  have hnuLocal : IsLocallyFiniteMeasure nu := physicalMeasure_locally_finite b mu
  have hnuRegular : nu.Regular := physicalMeasure_regular b mu
  refine ⟨nu,⟨hnuRegular,hnuLocal,?_⟩,?_⟩
  · intro F
    obtain ⟨f,hf⟩ := physical_continuous_test_extension b F
    have hint : (∫ E : ActualOperator.LowEnergy,F E ∂nu)=(∫ x : AboveOne,f x ∂mu) := by
      have h := physicalMeasure_integral b mu hmu.2.2.1 (f : AboveOne → ℝ)
      have he : (fun E : ActualOperator.LowEnergy => f (energyToAboveOne b E))=(F : ActualOperator.LowEnergy → ℝ) :=
        funext hf
      rw [he] at h
      exact h
    have hstat (g n : ℕ) (X : G.Moduli g n (fun _ => 0)) := sourceEnergyStatistic_extension S b X F f hf
    have hc := hmu.2.2.2.2 f
    simp only [hstat,←hint] at hc
    exact hc
  · intro nu' hnu'
    let : LocallyCompactSpace ActualOperator.LowEnergy :=
      (isLocallyClosed_Ico : IsLocallyClosed (Ico (0 : ℝ) (1/4))).locallyCompactSpace
    let : nu.Regular := hnuRegular
    let : nu'.Regular := hnu'.1
    have hprob := eventual_actual_wp_probability G gs ns hg lam hlam hdensity
    apply Measure.ext_of_integral_eq_on_compactlySupported
    intro F
    have h1 := hnu'.2.2 F
    have h2 := (show nu.Regular ∧ IsLocallyFiniteMeasure nu ∧
      ∀ F : C_c(ActualOperator.LowEnergy,ℝ),
        (∀ᶠ i in atTop,Integrable (fun X : G.Moduli (gs i) (ns i) (fun _ => 0) =>
          sourceEnergyStatistic S X F/(gs i : ℝ)) (wpProbability G (gs i) (ns i))) ∧
        Tendsto (fun i => ∫ X : G.Moduli (gs i) (ns i) (fun _ => 0),
          |sourceEnergyStatistic S X F/(gs i : ℝ)-(∫ E : ActualOperator.LowEnergy,F E ∂nu)|
          ∂wpProbability G (gs i) (ns i)) atTop (𝓝 0) from ?_).2.2 F
    · exact L1_constant_unique (fun i => wpProbability G (gs i) (ns i)) _ hprob h1.1
        (∫ E : ActualOperator.LowEnergy,F E ∂nu') (∫ E : ActualOperator.LowEnergy,F E ∂nu) h1.2 h2.2
    · refine ⟨hnuRegular,hnuLocal,?_⟩
      intro F
      obtain ⟨f,hf⟩ := physical_continuous_test_extension b F
      have hint : (∫ E : ActualOperator.LowEnergy,F E ∂nu)=(∫ x : AboveOne,f x ∂mu) := by
        have h := physicalMeasure_integral b mu hmu.2.2.1 (f : AboveOne → ℝ)
        have he : (fun E : ActualOperator.LowEnergy => f (energyToAboveOne b E))=(F : ActualOperator.LowEnergy → ℝ) := funext hf
        rw [he] at h
        exact h
      have hstat (g n : ℕ) (X : G.Moduli g n (fun _ => 0)) := sourceEnergyStatistic_extension S b X F f hf
      have hc := hmu.2.2.2.2 f
      simp only [hstat,←hint] at hc
      exact hc

end WP.V5.Spectral.PhysicalEnergy
