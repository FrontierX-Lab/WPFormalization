import Papers.WP.Proof.Spectral.Huang.PhysicalLimitFamily.Common
import Mathlib.Analysis.SpecificLimits.Basic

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

abbrev PositiveDensity := {lam:ℝ // 0 < lam}

def referenceGenus (i:ℕ) : ℕ:=i+3

def referenceCusps (lam:PositiveDensity)(i:ℕ) : ℕ:=⌊lam.val*(referenceGenus i:ℝ)⌋₊

lemma referenceGenus_tendsto : Tendsto referenceGenus atTop atTop:=tendsto_add_atTop_nat 3

lemma reference_density_tendsto (lam:PositiveDensity) :
    Tendsto (fun i=>(referenceCusps lam i:ℝ)/(referenceGenus i:ℝ)) atTop (𝓝 lam.val) := by
  exact (tendsto_nat_floor_mul_div_atTop lam.property.le).comp
    (tendsto_natCast_atTop_atTop.comp referenceGenus_tendsto)

variable {P:PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
  {H:HyperbolicCurveGeometry.{u,v,w} G}

/-- The output family is characterized by actual Cc spectral convergence
along EVERY admissible genus/cusp sequence. There is no auxiliary multiplier
or chosen reference sequence in this output property. -/
def PhysicalFamilyProperty (S:SpectralGeometry H)
    (nu:PositiveDensity→Measure ActualOperator.LowEnergy) : Prop:=
  ∀lam:PositiveDensity,∀gs ns:ℕ→ℕ,Tendsto gs atTop atTop→
    Tendsto (fun i=>(ns i:ℝ)/(gs i:ℝ)) atTop (𝓝 lam.val)→PhysicalLimitAt S gs ns (nu lam)

variable (G)(H)(A:HuangCarrierGeometry G H)(S:SpectralGeometry H)
  (RH:HuangSpectralRealization G H A S)
  (B:WP.V5.Local.Joint.SourceBundle A.ambient A.complete_domain)
  (W:WP.V5.Local.WPSource.ClassicalWPSource B)
  (D:WP.V5.Local.BorderedSource.ClassicalBorderedWPSource W A.bordered)
include G H A S RH B W D

/-- A UNIQUE physical Radon family is constructed from the exact universal
upstream orbital-L1 theorem. That prerequisite is paper-own and explicitly
conditional here; no positivity/measure/limit/law field is introduced. -/
theorem physical_limit_family_exists
    (hOrb:∀(gs ns:ℕ→ℕ),Tendsto gs atTop atTop→∀lam:ℝ,0 < lam→
      Tendsto (fun i=>(ns i:ℝ)/(gs i:ℝ)) atTop (𝓝 lam)→
        actualOrbitalL1Target G H A gs ns lam)(b:HuangBump) :
    ∃!nu:PositiveDensity→Measure ActualOperator.LowEnergy,PhysicalFamilyProperty S nu := by
  have hex:∀lam:PositiveDensity,∃nu:Measure ActualOperator.LowEnergy,
      PhysicalLimitAt S referenceGenus (referenceCusps lam) nu:=by
    intro lam
    obtain ⟨nu,hnu,_hu⟩:=source_physical_energy_continuous_L1 G H A S RH B W D
      referenceGenus (referenceCusps lam) referenceGenus_tendsto lam.val lam.property
      (reference_density_tendsto lam)
      (hOrb _ _ referenceGenus_tendsto lam.val lam.property (reference_density_tendsto lam)) b
    exact ⟨nu,hnu⟩
  choose nu hnu using hex
  refine ⟨nu,?_,?_⟩
  · intro lam gs ns hg hd
    obtain ⟨mu,hmref,hm⟩:=common_physical_source_limit G H A S RH B W D
      referenceGenus (referenceCusps lam) gs ns referenceGenus_tendsto hg lam.val lam.property
      (reference_density_tendsto lam) hd
      (hOrb _ _ referenceGenus_tendsto lam.val lam.property (reference_density_tendsto lam))
      (hOrb _ _ hg lam.val lam.property hd) b
    have he:mu=nu lam:=physical_limit_unique S referenceGenus (referenceCusps lam)
      (eventual_actual_wp_probability G _ _ referenceGenus_tendsto lam.val lam.property
        (reference_density_tendsto lam)) mu (nu lam) hmref (hnu lam)
    exact he ▸ hm
  · intro mu hmu
    funext lam
    exact physical_limit_unique S referenceGenus (referenceCusps lam)
      (eventual_actual_wp_probability G _ _ referenceGenus_tendsto lam.val lam.property
        (reference_density_tendsto lam)) (mu lam) (nu lam)
      (hmu lam referenceGenus (referenceCusps lam) referenceGenus_tendsto (reference_density_tendsto lam))
      (hnu lam)

end WP.V5.Spectral.PhysicalFamily
