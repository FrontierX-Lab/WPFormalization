import Papers.WP.Proof.Spectral.Funnel.PositiveOrbitalMeasure.Positive
import Papers.WP.Proof.Coefficients.V5PositiveRiesz.Representation

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
universe u v w
namespace WP.V5.Spectral.PositiveOrbital
open WP WP.External WP.V5.Spectral WP.V5.Spectral.OrientedFunnel
open WP.V5.Spectral.NativeFullAssembly WP.V5.Task2.CriticalMoving.Next
open WP.V5.Spectral.CriticalMeanProof WP.V5.Spectral.CriticalCountProof
open WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.External.PlanarJordanGeometry WP.External.PlanarRegionGeometry
open MeasureTheory Set Real
open scoped CompactlySupported

variable {P : PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
  (H : HyperbolicCurveGeometry.{u,v,w} G) (A : HuangCarrierGeometry G H)
  (Bsrc : WP.V5.Local.Joint.SourceBundle A.ambient A.complete_domain)
  (Wsrc : ClassicalWPSource Bsrc) (Dsrc : ClassicalBorderedWPSource Wsrc A.bordered)
  (BG : ∀s:Waist,CoreGeodesicBackground s)
  (J : PlanarJordanClassics) (PC : PlanarRegionClassics)
include G H A Bsrc Wsrc Dsrc BG J PC

/-- Actual positive orbital Radon representation, constructed from the
true full oriented geometric pairing. No measure or pairing identity is a
premise, and no proof-carrying Riesz constructor occurs in this public TYPE. -/
theorem exists_unique_actual_orbital_measure :
    ∃!mu:Measure ℝ,mu.Regular ∧ IsLocallyFiniteMeasure mu ∧
      ∀phi:C_c(ℝ,ℝ),(∫x,phi x ∂mu)=orbitalPairing phi := by
  let L := orbitalPositiveLinearMap G H A Bsrc Wsrc Dsrc BG J PC
  obtain ⟨mu,hmu,hunique⟩ := WP.V5.Stage1.PositiveRiesz.positive_riesz_representation_proved L
  refine ⟨mu,⟨hmu.1,hmu.2.1,?_⟩,?_⟩
  · intro phi
    exact hmu.2.2 phi
  · intro nu hnu
    apply hunique nu
    exact hnu

/-- The original first-correction functional is the newly CONSTRUCTED
positive Radon measure on compact continuous even tests. In particular the
paper's compact even C-infinity tests are included. This is not the eta2
energy/multiplier pushforward identification. -/
theorem exists_actual_orbital_measure_and_kappa :
    ∃mu:Measure ℝ,mu.Regular ∧ IsLocallyFiniteMeasure mu ∧
      (∀phi:C_c(ℝ,ℝ),(∫x,phi x ∂mu)=orbitalPairing phi) ∧
      (∀(phi:C_c(ℝ,ℝ))(T B:ℝ)(hphi:HuangTest phi T B),
        correctionW2 G H A (ofHuangTest phi T B hphi)=(∫x,phi x ∂mu)) := by
  obtain ⟨mu,hmu,_⟩ := exists_unique_actual_orbital_measure G H A Bsrc Wsrc Dsrc BG J PC
  refine ⟨mu,hmu.1,hmu.2.1,hmu.2.2,?_⟩
  intro phi T B hphi
  have he : evenLift phi=(phi:ℝ→ℝ) := by
    funext u
    unfold evenLift
    rcases le_total 0 u with hu|hu
    · rw [abs_of_nonneg hu]
    · rw [abs_of_nonpos hu,hphi.2.2.2.1 u]
  have hk := source_correction_w2_full_oriented_orbital G H A Bsrc Wsrc Dsrc BG J PC
    (ofHuangTest phi T B hphi) T B hphi
  have hp := hmu.2.2 phi
  unfold orbitalPairing at hp
  rw [he] at hp
  exact hk.trans hp.symm
end WP.V5.Spectral.PositiveOrbital
