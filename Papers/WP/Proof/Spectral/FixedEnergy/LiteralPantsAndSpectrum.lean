import Papers.WP.Proof.Spectral.FixedEnergy.CompactL1Sharp
import Papers.WP.Proof.Spectral.FixedEnergy.LiteralExpectedSpectrum
import Papers.WP.Proof.Local.RawRootedFibre.SourceLabels

/-! The fixed-energy pants and spectrum limits with the original cusp labels
constructed on the same Weil–Petersson source at every sample. -/
noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 10000

open Set Filter MeasureTheory
open scoped UpperHalfPlane ENNReal CompactlySupported _root_.Topology

universe u v w z

namespace WP.V5.Stage1.FixedEnergy

open WP WP.External WP.RandomGeometry
open WP.External.HyperbolicPacking WP.External.ShortActualCutRealizationGeometry
open WP.External.ShortFillingGeometry
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Stage1.TrueCutRecording WP.V5.Stage1.CoherentLift
open WP.V5.Stage1.LocalizedLowerCount WP.V5.Stage1.PantsEnergy
open WP.Geometry.HyperbolicCusps WP.V5.Local
open WP.V5.Task2.CriticalMoving.Next
open WP.V5.Spectral WP.V5.Spectral.FunnelLongWaist WP.V5.Spectral.NativeFullAssembly
open WP.V5.Spectral.FunnelEnergyProof
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Wrappers

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : HuangCarrierGeometry G H}
  {B : SourceBundle A.ambient A.complete_domain}
  (W : ClassicalWPSource B)
  (T : MulticurveTopology.{u,v,w,z} G H) (AC : AmbientCurveCompatibility A.ambient T)

include AC in
private theorem fixed_energy_sample_stable {g n : ℕ}
    (X : G.Moduli g n (fun _ => 0)) : Stable g n := by
  let S := A.ambient.model g n X
  have hInterior : UpperHalfPlane.I ∈ interior S.surface.domain := by
    change UpperHalfPlane.I ∈ interior (A.ambient.model g n X).surface.domain
    rw [AC.complete_domain g n X, interior_univ]
    exact mem_univ _
  obtain ⟨r, hr, _, _, hArea⟩ := S.surface.local_area UpperHalfPlane.I hInterior
  have hVolume : 0 < (volume : Measure UpperHalfPlane) (Metric.ball UpperHalfPlane.I r) :=
    Metric.isOpen_ball.measure_pos volume ⟨UpperHalfPlane.I, Metric.mem_ball_self hr⟩
  have hPos : 0 < S.surface.area univ := by
    rw [← hArea _ Subset.rfl Metric.isOpen_ball.measurableSet] at hVolume
    exact hVolume.trans_le (measure_mono (subset_univ _))
  rw [S.gauss_bonnet] at hPos
  have hEuler : 0 < S.negativeEuler := by
    by_contra! h
    simp [Nat.eq_zero_of_le_zero h] at hPos
  have h := S.euler_eq
  rw [(A.ambient.topology g n X).1, (A.ambient.topology g n X).2,
    A.ambient.cusped g n X, add_zero] at h
  unfold Stable
  omega

/-- The fixed source's cusp index on the original coherent lift. -/
private def fixed_energy_source_labels (n : ℕ → ℕ) (g : ℕ)
    (X : G.Moduli g (n g) (fun _ => 0)) :=
  WP.V5.RawFibre.sourceCuspEquiv W g (n g) (fixed_energy_sample_stable (A := A) T AC X) X

private theorem fixed_energy_source_labels_agree (n : ℕ → ℕ) (g : ℕ)
    (hs : Stable g (n g)) :
    SourceLabelsAgree A.ambient AC.complete_domain (fixed_energy_source_labels (A := A) W T AC n g) W hs :=
  WP.V5.RawFibre.sourceCuspEquiv_labels W g (n g) hs

variable (D : ClassicalBorderedWPSource W A.bordered)
  (Cuts : ActualCutRealizationData A.ambient T AC.complete_domain)
  (MI : MirzakhaniIntegration G H T)
  (n : ℕ → ℕ)
  (hSub : Tendsto (fun g => (n g : ℝ) / g) atTop (𝓝 0))
  (hFast : Tendsto (fun g : ℕ => (n g : ℝ) / Real.sqrt (g : ℝ)) atTop atTop)

include D Cuts MI hSub hFast in
/-- The original V.3 on the physical pants catalogue and literal funnel
intensity. The normalized counts are square integrable eventually. -/
theorem literal_pants_energy_count_L2 (t : ActualOperator.LowEnergy) :
    (∀ᶠ g in atTop, MemLp (fun X : G.Moduli g (n g) (fun _ => 0) =>
      (pantsEnergyCount H X t.val : ℝ) / ((n g : ℝ) ^ 2 / g)) 2 (wpProbability G g (n g))) ∧
    Tendsto (fun g => ∫ X : G.Moduli g (n g) (fun _ => 0),
      ((pantsEnergyCount H X t.val : ℝ) / ((n g : ℝ) ^ 2 / g) -
        (fixedEnergyLimitMeasure literalFunnelFamily (Iic t)).toReal) ^ 2
      ∂wpProbability G g (n g)) atTop (𝓝 0) := by
  let b := fixed_energy_source_labels (A := A) W T AC n
  have hLabels := fixed_energy_source_labels_agree (A := A) W T AC n
  have hn := pants_fast_cusps_tendsto_atTop n hFast
  let L : ℝ := (energyHomeomorph.symm t : ℝ)
  let μ := ∫ s in Ioc 0 L, Real.sinh (s / 2) / (8 * Real.pi ^ 2)
  have hMom := sublinear_pants_waist_second_moment A.ambient T AC Cuts MI W D.slices
    WP.Geometry.Classical.bordered_geodesic_classics n b hLabels hn hSub hFast L
    (energyHomeomorph.symm t).property
  have hI := (real_normalized_pants_moment n hFast L 2 (μ ^ 2) (sq_nonneg μ) hMom).2
  refine ⟨?_, sublinear_pants_energy_count_L2 A.ambient T AC Cuts MI W D.slices
    WP.Geometry.Classical.bordered_geodesic_classics n b hLabels hn hSub hFast
    literalFunnelFamily t⟩
  filter_upwards [hI] with g hi
  have hCount (X : G.Moduli g (n g) (fun _ => 0)) :
      (pantsEnergyCount H X t.val : ℝ) = (H.pantsCount X L : ℝ) := by
    have h := (pantsEnergyPointMeasure_count H X t).symm.trans
      (pantsEnergyPointMeasure_prefix H X t)
    exact_mod_cast h
  simp_rw [hCount]
  have hMeas : Measurable (fun X : G.Moduli g (n g) (fun _ => 0) =>
      (H.pantsCount X L : ℝ) / ((n g : ℝ) ^ 2 / g)) :=
    ((measurable_of_countable (fun a : ℕ => (a : ℝ))).comp (H.measurable_pantsCount L)).div_const _
  exact (memLp_two_iff_integrable_sq hMeas.aestronglyMeasurable).mpr hi

variable (RG : MulticurveRestrictionGeometry G H T)
  (S : SpectralGeometry H) (RH : HuangSpectralRealization G H A S)

include D Cuts MI hSub hFast RG S RH in
/-- The original sharp-window (V.4) count comparison on the literal positive
spectrum and the original pants count, including the zero threshold. -/
theorem literal_fixed_energy_pants_spectrum_L1 (t : ActualOperator.LowEnergy) :
    Tendsto (fun g => ∫ X : G.Moduli g (n g) (fun _ => 0),
      |actualPositiveEnergyPrefixCount W (closed_source_graph_certificates W) X t /
        ((n g : ℝ) ^ 2 / g) - (pantsEnergyCount H X t.val : ℝ) / ((n g : ℝ) ^ 2 / g)|
        ∂wpProbability G g (n g)) atTop (𝓝 0) :=
  actual_fixed_energy_pants_spectrum_L1_all_sharp W D (closed_source_graph_certificates W)
    T AC MI n (pants_fast_cusps_tendsto_atTop n hFast) hSub hFast Cuts S RH
    SchulzeExact.literalNormalSourceFamily literal_core_geodesic_background
    WP.Topology.PlanarJordan.classics WP.Topology.PlanarRegions.classics normalizedHuangBump
    WP.Geometry.Classical.bordered_geodesic_classics RG (fixed_energy_source_labels (A := A) W T AC n)
    (fixed_energy_source_labels_agree (A := A) W T AC n) t

include D Cuts MI hSub hFast RG S RH in
/-- Theorem 19.1 for the actual positive spectrum and the literal funnel
pushforward. The sharp isolation estimate is used in the count comparison. -/
theorem literal_fixed_energy_compact_L1
    (f : C_c(ActualOperator.LowEnergy, ℝ)) :
    let ν := fixedEnergyLimitMeasure literalFunnelFamily
    let d (g : ℕ) := (n g : ℝ) ^ 2 / g
    let Z (g : ℕ) (X : G.Moduli g (n g) (fun _ => 0)) :=
      actualPositiveEnergyTest W (closed_source_graph_certificates W) g (n g) X f / d g
    (∀ᶠ g in atTop, Integrable (Z g) (wpProbability G g (n g))) ∧
    Tendsto (fun g => ∫ X, |Z g X - ∫ e, f e ∂ν| ∂wpProbability G g (n g)) atTop (𝓝 0) ∧
    Tendsto (fun g => ∫ X, Z g X ∂wpProbability G g (n g)) atTop (𝓝 (∫ e, f e ∂ν)) ∧
    (∀ ε : ℝ, 0 < ε → Tendsto
      (fun g => wpProbability G g (n g) {X | ε < |Z g X - ∫ e, f e ∂ν|}) atTop (𝓝 0)) := by
  simpa only [fixedEnergyLimitMeasure_eq_intensity] using
    actual_fixed_energy_compact_L1_sharp W D (closed_source_graph_certificates W) T AC MI
      n hSub hFast Cuts S RH SchulzeExact.literalNormalSourceFamily literal_core_geodesic_background
      WP.Topology.PlanarJordan.classics WP.Topology.PlanarRegions.classics normalizedHuangBump
      WP.Geometry.Classical.bordered_geodesic_classics RG (fixed_energy_source_labels (A := A) W T AC n)
      (fixed_energy_source_labels_agree (A := A) W T AC n) f

end WP.V5.Stage1.FixedEnergy
