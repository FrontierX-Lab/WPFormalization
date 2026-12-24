import Papers.WP.Proof.Spectral.Huang.PositiveDensityRadon.Uniqueness

/-! An actual positive Radon spectral limit on the multiplier domain,
from the original upstream orbital L1 theorem. No measure is an input. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency.types false
universe u v w
namespace WP.V5.Spectral.PositiveDensityRadon
open WP.External WP.V5.Local.WPSource CriticalMeanProof PositiveDensityLimit
open MeasureTheory Set Filter Real
open scoped _root_.Topology

variable {P : PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
  (H : HyperbolicCurveGeometry.{u,v,w} G) (A : HuangCarrierGeometry G H)
  (S : SpectralGeometry H) (RH : HuangSpectralRealization G H A S)
  (B : WP.V5.Local.Joint.SourceBundle A.ambient A.complete_domain) (W : ClassicalWPSource B)
  (D : WP.V5.Local.BorderedSource.ClassicalBorderedWPSource W A.bordered)
include G H A S RH B W D

/-- A genuine positive Radon measure is PRODUCED, with actual smooth
spectral L1 convergence to its integral. The only missing OWN prerequisite
is the precise upstream actual orbital L1 statement, explicitly in TYPE.
No arbitrary measure, desired limit/positivity or probability law is supplied. -/
theorem source_actual_multiplier_radon_L1_exists
    (gs ns : ℕ → ℕ) (hg : Tendsto gs atTop atTop) (lam : ℝ) (hlam : 0<lam)
    (hdensity : Tendsto (fun i => (ns i : ℝ)/(gs i : ℝ)) atTop (𝓝 lam))
    (hOrb : actualOrbitalL1Target G H A gs ns lam) (b : HuangBump) :
    ∃ mu : Measure AboveOne,mu.Regular ∧ IsLocallyFiniteMeasure mu ∧
      ∀ phi : MultiplierTest,
        ((∫ x : AboveOne,phi x ∂mu)=multiplierValue S b gs ns phi) ∧
        (∀ᶠ i in atTop, Integrable (fun X : G.Moduli (gs i) (ns i) (fun _ => 0) =>
          exceptionalStatistic S b X phi/(gs i : ℝ)) (wpProbability G (gs i) (ns i))) ∧
        Tendsto (fun i => ∫ X : G.Moduli (gs i) (ns i) (fun _ => 0),
          |exceptionalStatistic S b X phi/(gs i : ℝ)-(∫ x : AboveOne,phi x ∂mu)|
          ∂wpProbability G (gs i) (ns i)) atTop (𝓝 0) := by
  obtain ⟨L,hL,hpos,_hlocal⟩ := source_positive_locally_bounded_functional_exists G H A S RH B W D
    gs ns hg lam hlam hdensity hOrb b
  obtain ⟨mu,hmu,hmuLocal,hmuTest⟩ := positive_smooth_functional_has_radon L hpos
  refine ⟨mu,hmu,hmuLocal,?_⟩
  intro phi
  have he : (∫ x : AboveOne,phi x ∂mu)=multiplierValue S b gs ns phi := (hmuTest phi).trans (hL phi)
  have hl := actual_expectation_tendsto_multiplier_value G H A S RH B W D gs ns hg lam hlam hdensity hOrb b phi
  refine ⟨he,hl.2.1,?_⟩
  rw [he]
  exact hl.2.2

/-- The ORIGINAL actual smooth expectation limit determines a UNIQUE
positive Radon multiplier measure. In particular the arbitrary positive
extension used internally by RMK does not survive as a choice assumption. -/
theorem source_actual_unique_multiplier_radon_L1
    (gs ns : ℕ → ℕ) (hg : Tendsto gs atTop atTop) (lam : ℝ) (hlam : 0<lam)
    (hdensity : Tendsto (fun i => (ns i : ℝ)/(gs i : ℝ)) atTop (𝓝 lam))
    (hOrb : actualOrbitalL1Target G H A gs ns lam) (b : HuangBump) :
    ∃! mu : Measure AboveOne,mu.Regular ∧ IsLocallyFiniteMeasure mu ∧
      ∀ phi : MultiplierTest,
        ((∫ x : AboveOne,phi x ∂mu)=multiplierValue S b gs ns phi) ∧
        (∀ᶠ i in atTop, Integrable (fun X : G.Moduli (gs i) (ns i) (fun _ => 0) =>
          exceptionalStatistic S b X phi/(gs i : ℝ)) (wpProbability G (gs i) (ns i))) ∧
        Tendsto (fun i => ∫ X : G.Moduli (gs i) (ns i) (fun _ => 0),
          |exceptionalStatistic S b X phi/(gs i : ℝ)-(∫ x : AboveOne,phi x ∂mu)|
          ∂wpProbability G (gs i) (ns i)) atTop (𝓝 0) := by
  obtain ⟨mu,hmu,hmuLocal,hmuTest⟩ := source_actual_multiplier_radon_L1_exists G H A S RH B W D
    gs ns hg lam hlam hdensity hOrb b
  refine ⟨mu,⟨hmu,hmuLocal,hmuTest⟩,?_⟩
  intro nu hnu
  let : IsLocallyFiniteMeasure mu := hmuLocal
  let : IsLocallyFiniteMeasure nu := hnu.2.1
  apply locally_finite_measure_eq_of_multiplier_tests nu mu
  intro phi
  exact (hnu.2.2 phi).1.trans (hmuTest phi).1.symm

end WP.V5.Spectral.PositiveDensityRadon
