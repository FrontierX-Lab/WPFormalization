import Papers.WP.Proof.Spectral.FixedEnergy.CompactL1
import Papers.WP.Proof.Spectral.FixedEnergy.PantsSpectrumMatchingSharp

/-! The original fixed-energy spectral density theorem with the sharp isolation window. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Stage1.FixedEnergy
open Set MeasureTheory Filter WP.V5.Task2.CriticalMoving
open scoped _root_.Topology CompactlySupported

local notation "E" => ActualOperator.LowEnergy

universe u v w z
open WP WP.External WP.RandomGeometry
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry WP.External.ShortActualCutRealizationGeometry
open WP.External.ShortBorderedLoopGeometry WP.External.ShortBorderedPeripheralGeometry
open WP.External.PlanarJordanGeometry WP.External.PlanarRegionGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource WP.V5.Local.BorderedWP WP.V5.Stage1.CoherentLift
open WP.V5.Stage1.TrueCutRecording
open WP.V5.Spectral WP.V5.Spectral.CriticalCountProof WP.V5.Spectral.FullMultiplicity
open WP.V5.Spectral.FunnelEnergyProof WP.V5.Spectral.NativeFullAssembly
open WP.Geometry.HyperbolicCusps
open WP.V5.Task2.CriticalMoving.Next WP.V5.Task2.CriticalMoving.Wrappers

/-- Theorem 19.1 for continuous compact physical-energy tests, using
the original sharp collar window in the proof of (V.4). -/
theorem actual_fixed_energy_compact_L1_sharp {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    {H : HyperbolicCurveGeometry.{u,v,w} G} {A : HuangCarrierGeometry G H}
    {B : SourceBundle A.ambient A.complete_domain}
    (W : ClassicalWPSource B) (D : ClassicalBorderedWPSource W A.bordered)
    (hGraph : SourceGraphCertificates W)
    (T : MulticurveTopology.{u,v,w,z} G H) (AC : AmbientCurveCompatibility A.ambient T)
    (MI : MirzakhaniIntegration G H T)
    (n : ℕ → ℕ)
    (hSub : Tendsto (fun g => (n g : ℝ) / g) atTop (𝓝 0))
    (hFast : Tendsto (fun g : ℕ => (n g : ℝ) / Real.sqrt (g : ℝ)) atTop atTop)
    (Cuts : ActualCutRealizationData A.ambient T AC.complete_domain)
    (S : SpectralGeometry H) (RH : HuangSpectralRealization G H A S)
    (F : SchulzeExact.NormalSourceFamily) (BG : ∀ s : Waist, CoreGeodesicBackground s)
    (J : PlanarJordanClassics) (PC : PlanarRegionClassics) (h : HuangBump)
    (BGCut : ∀ (B₀ : BorderedGeometry.{u,w}) (R : BoundaryRealization B₀),
      (intrinsicInterior B₀).Nonempty → PrimitiveBoundaryClassics B₀ R ∧
        Nonempty (BorderedLoopStraighteningClassics B₀ R) ∧
        Nonempty (BorderedPeripheralClassics B₀ R))
    (RG : MulticurveRestrictionGeometry G H T)
    (b : ∀ g (Y : G.Moduli g (n g) (fun _ => 0)),
      Fin (n g) ≃ ParabolicCuspClass (chosenSourceLift (A.ambient.model g (n g) Y).surface).group)
    (hLabels : ∀ g hs, SourceLabelsAgree A.ambient AC.complete_domain (b g) W hs)
    (f : C_c(E,ℝ)) :
    let ν := fixedEnergyLimitMeasure (SchulzeExact.positiveFamily F)
    let d (g : ℕ) := (n g : ℝ)^2 / g
    let Z (g : ℕ) (X : G.Moduli g (n g) (fun _ => 0)) := actualPositiveEnergyTest W hGraph g (n g) X f / d g
    (∀ᶠ g in atTop, Integrable (Z g) (wpProbability G g (n g))) ∧
    Tendsto (fun g => ∫ X, |Z g X - ∫ e, f e ∂ν| ∂wpProbability G g (n g)) atTop (𝓝 0) ∧
    Tendsto (fun g => ∫ X, Z g X ∂wpProbability G g (n g)) atTop (𝓝 (∫ e, f e ∂ν)) ∧
    (∀ ε : ℝ, 0 < ε → Tendsto
      (fun g => wpProbability G g (n g) {X | ε < |Z g X - ∫ e, f e ∂ν|}) atTop (𝓝 0)) := by
  have hn := pants_fast_cusps_tendsto_atTop n hFast
  exact actual_fixed_energy_compact_L1_of_prefix W D hGraph n hSub hFast S RH F BG J PC h
    (actual_fixed_energy_prefix_L1_all_sharp W D hGraph T AC MI n hn hSub hFast
      Cuts S RH F BG J PC h BGCut RG b hLabels) f

end WP.V5.Stage1.FixedEnergy
