import Papers.WP.Proof.Spectral.FixedEnergy.PantsSpectrumMatching

/-! Appendix V and Theorem 19.1 with the original fixed collar window in the count. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 10000

universe u v w z

namespace WP.V5.Stage1.FixedEnergy

open Set Filter MeasureTheory WP WP.External WP.RandomGeometry
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry
open WP.External.ShortBorderedLoopGeometry WP.External.ShortBorderedPeripheralGeometry
open WP.External.PlanarJordanGeometry WP.External.PlanarRegionGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.FN WP.V5.Local.CoreMarking
open WP.V5.Local.Representation WP.V5.Local.WPSource WP.V5.Local.BorderedSource WP.V5.Local.BorderedWP
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.TrueCutRecording WP.V5.Stage1.LocalizedLowerCount
open WP.V5.Stage1.PantsEnergy WP.V5.Stage1.PantsTrimming WP.V5.Stage1.CriticalMatching
open WP.V5.Spectral WP.V5.Spectral.FunnelEnergyProof WP.V5.Spectral.NativeFullAssembly
open WP.V5.Critical.DisjointPants
open WP.Geometry.HyperbolicCusps
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next WP.V5.Task2.CriticalMoving.Wrappers
open scoped ENNReal Asymptotics _root_.Topology Classical

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G}
  {A : HuangCarrierGeometry G H} {B : SourceBundle A.ambient A.complete_domain}
  (W : ClassicalWPSource B) (D : ClassicalBorderedWPSource W A.bordered)
  (hGraph : SourceGraphCertificates W)
  (T : MulticurveTopology.{u,v,w,z} G H) (AC : AmbientCurveCompatibility A.ambient T)
  (MI : MirzakhaniIntegration G H T)
  (n : ℕ → ℕ) (hn : Tendsto n atTop atTop)
  (hd : Tendsto (fun g => (n g : ℝ) / g) atTop (𝓝 0))
  (hfast : Tendsto (fun g : ℕ => (n g : ℝ) / Real.sqrt (g : ℝ)) atTop atTop)

include D AC MI hn hd hfast in
/-- Equation (V.4) on the actual WP surface with the paper's sharp collar
collision window (4S+8R+1) in the spectral lower bound. -/
theorem actual_fixed_energy_pants_spectrum_L1_sharp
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
    (t : ActualOperator.LowEnergy) (ht : 0 < t.val) :
    Tendsto (fun g => ∫ X : G.Moduli g (n g) (fun _ => 0),
      |actualPositiveEnergyPrefixCount W hGraph X t / ((n g : ℝ)^2/g) -
        (pantsEnergyCount H X t.val : ℝ) / ((n g : ℝ)^2/g)| ∂wpProbability G g (n g))
      atTop (𝓝 0) := by
  apply actual_fixed_energy_pants_spectrum_L1_of_buffered_count W D hGraph T AC MI n hn hd hfast
    Cuts S RH F BG J PC h BGCut b hLabels t ht
  intro a ha hat d hd₀
  let F₀ := SchulzeExact.positiveFamily F
  have stable03 : WP.Stable 0 3 := by decide
  obtain ⟨U,hU,hLower⟩ := actual_buffered_pants_prefix_le_spectrum_sharp W D.slices hGraph T AC Cuts
    F₀ stable03 RG a t ha hat
  obtain ⟨R,hR,hLower'⟩ := hLower d hd₀
  obtain ⟨hFD,hLD⟩ := sublinear_sharp_pants_collision_deletion_majorant_isLittleO
    A.ambient T AC W D.slices (fun g => g) n tendsto_id hn hd b hLabels U R hU.le hR.le
  refine ⟨U,hU,(fun g X => sharpPantsCollisionDeletionMajorant A.ambient T AC (b g) X U R),
    fun g X => sharp_pants_collision_deletion_majorant_ne_top A.ambient T AC (b g) X U R,?_,hFD,hLD,?_⟩
  · filter_upwards [eventually_ge_atTop (4:ℕ)] with g hg
    have hs : WP.Stable g (n g) := by unfold WP.Stable; omega
    exact sharp_pants_collision_deletion_majorant_measurable A.ambient T AC (b g) W D.slices hg hs
      (hLabels g hs) U R
  · filter_upwards [eventually_ge_atTop (4:ℕ),hn.eventually_ge_atTop 1] with g hg hng
    exact fun X => hLower' g (n g) X hng hg (b g)

include D AC MI hn hd hfast in
/-- Theorem 19.1 for positive prefixes using (V.4) with the original
sharp collar window. -/
theorem actual_fixed_energy_prefix_L1_sharp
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
    (t : ActualOperator.LowEnergy) (ht : 0 < t.val) :
    (∀ᶠ g in atTop, Integrable (fun X : G.Moduli g (n g) (fun _ => 0) =>
      actualPositiveEnergyPrefixCount W hGraph X t / ((n g : ℝ)^2/g)) (wpProbability G g (n g))) ∧
    Tendsto (fun g => ∫ X : G.Moduli g (n g) (fun _ => 0),
      |actualPositiveEnergyPrefixCount W hGraph X t / ((n g : ℝ)^2/g) -
        (fixedEnergyLimitMeasure (SchulzeExact.positiveFamily F) (Iic t)).toReal|
        ∂wpProbability G g (n g)) atTop (𝓝 0) := by
  exact actual_fixed_energy_prefix_L1_of_matching W D hGraph T AC MI n hn hd hfast
    Cuts S RH F BG J PC h BGCut b hLabels t ht
    (actual_fixed_energy_pants_spectrum_L1_sharp W D hGraph T AC MI n hn hd hfast Cuts S RH
      F BG J PC h BGCut RG b hLabels t ht)

include D AC MI hn hd hfast in
/-- Equation (V.4) with the sharp collar window at every subquarter threshold. -/
theorem actual_fixed_energy_pants_spectrum_L1_all_sharp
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
    (t : ActualOperator.LowEnergy) :
    Tendsto (fun g => ∫ X : G.Moduli g (n g) (fun _ => 0),
      |actualPositiveEnergyPrefixCount W hGraph X t / ((n g : ℝ)^2/g) -
        (pantsEnergyCount H X t.val : ℝ) / ((n g : ℝ)^2/g)| ∂wpProbability G g (n g))
      atTop (𝓝 0) := by
  by_cases ht : 0 < t.val
  · exact actual_fixed_energy_pants_spectrum_L1_sharp W D hGraph T AC MI n hn hd hfast Cuts S RH
      F BG J PC h BGCut RG b hLabels t ht
  have ht₀ : t.val = 0 := le_antisymm (le_of_not_gt ht) t.property.1
  simp only [actual_fixed_energy_zero_prefix_count W hGraph _ t ht₀,
    actual_fixed_energy_zero_pants_count _ t ht₀, Nat.cast_zero, zero_div, sub_zero, abs_zero, integral_zero]
  exact tendsto_const_nhds

include D AC MI hn hd hfast in
/-- Theorem 19.1 at all subquarter thresholds with the sharp collar window. -/
theorem actual_fixed_energy_prefix_L1_all_sharp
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
    (t : ActualOperator.LowEnergy) :
    (∀ᶠ g in atTop, Integrable (fun X : G.Moduli g (n g) (fun _ => 0) =>
      actualPositiveEnergyPrefixCount W hGraph X t / ((n g : ℝ)^2/g)) (wpProbability G g (n g))) ∧
    Tendsto (fun g => ∫ X : G.Moduli g (n g) (fun _ => 0),
      |actualPositiveEnergyPrefixCount W hGraph X t / ((n g : ℝ)^2/g) -
        (fixedEnergyLimitMeasure (SchulzeExact.positiveFamily F) (Iic t)).toReal|
        ∂wpProbability G g (n g)) atTop (𝓝 0) := by
  by_cases ht : 0 < t.val
  · exact actual_fixed_energy_prefix_L1_sharp W D hGraph T AC MI n hn hd hfast Cuts S RH F BG
      J PC h BGCut RG b hLabels t ht
  have ht₀ : t.val = 0 := le_antisymm (le_of_not_gt ht) t.property.1
  have hn₀ {g m : ℕ} (X : G.Moduli g m (fun _ => 0)) :
      actualPositiveEnergyPrefixCount W hGraph X t = 0 :=
    actual_fixed_energy_zero_prefix_count W hGraph X t ht₀
  simp only [hn₀,zero_div,fixed_energy_zero_prefix_mass (SchulzeExact.positiveFamily F) t ht₀,
    ENNReal.toReal_zero,sub_zero,abs_zero,integral_zero]
  exact ⟨Eventually.of_forall (fun _ => integrable_zero _ _ _),tendsto_const_nhds⟩

end WP.V5.Stage1.FixedEnergy
