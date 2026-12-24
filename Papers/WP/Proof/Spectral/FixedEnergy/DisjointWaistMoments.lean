import Papers.WP.Proof.Critical.PantsTrimming.Count
import Papers.WP.Proof.Spectral.FixedEnergy.SublinearIntensity

/-! The one- and two-pants terms of (V.3) on the original physical windows. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Stage1.FixedEnergy

open Set Filter MeasureTheory WP WP.External WP.Critical WP.RandomGeometry
open WP.V5.Critical.DisjointPants WP.V5.Stage1.PantsTrimming
open scoped ENNReal _root_.Topology BigOperators

universe u v w z

private theorem sublinear_pants_prefactor (P : PsiTheory) (n : ℕ → ℕ)
    (hn : Tendsto n atTop atTop) (hd : Tendsto (fun g => (n g : ℝ) / g) atTop (𝓝 0))
    (r : ℕ) :
    Tendsto (fun g => survivingMixedPrefactor P g (n g) r 0 / (((n g : ℝ) ^ 2 / g) ^ r))
      atTop (𝓝 ((1 / (16 * Real.pi ^ 2)) ^ r)) := by
  have hLabel := pants_fixed_descFactorial_limit (2 * r) n hn
  have hVol : Tendsto (fun g : ℕ => (8 * Real.pi ^ 2 * (g : ℝ)) ^ r *
      volumeModel P g (n g - r) / volumeModel P g (n g)) atTop (𝓝 1) := by
    simpa only [Nat.sub_zero, Nat.mul_zero, Nat.add_zero] using
      surviving_mixed_volume_ratio P n hn hd r 0
  have hprod := (hLabel.mul hVol).div_const ((16 * Real.pi ^ 2) ^ r)
  rw [show (1 : ℝ) * 1 / (16 * Real.pi ^ 2) ^ r = (1 / (16 * Real.pi ^ 2)) ^ r by
    simp only [one_mul, div_pow, one_pow]] at hprod
  apply hprod.congr'
  filter_upwards [eventually_ge_atTop (2 : ℕ), hn.eventually_ge_atTop 1] with g hg hng
  have hg0 : (g : ℝ) ≠ 0 := by exact_mod_cast (show g ≠ 0 by omega)
  have hn0 : (n g : ℝ) ≠ 0 := by exact_mod_cast (show n g ≠ 0 by omega)
  have hv : volumeModel P g (n g) ≠ 0 := (volume_pos P g _ hg).ne'
  have h16 : (16 * Real.pi ^ 2 : ℝ) = 8 * Real.pi ^ 2 * 2 := by ring
  simp only [survivingMixedPrefactor, Nat.add_zero, Nat.sub_zero, Nat.mul_zero, h16,
    div_pow, mul_pow, pow_mul]
  field_simp

/-- For every fixed ordered disjoint tuple size, the source WP mean on
bounded physical waist windows, divided by `(n²/g)^r`, tends to the product
of the (19.1) waist intensities. Orders one and two give the first moment and
the disjoint second-moment term of (V.3). -/
theorem sublinear_disjoint_waist_moments {P : PsiTheory}
    {G : WeilPeterssonGeometry.{u,v} P} {H : HyperbolicCurveGeometry.{u,v,w} G}
    (T : MulticurveTopology.{u,v,w,z} G H) (MI : MirzakhaniIntegration G H T)
    (n : ℕ → ℕ) (hn : Tendsto n atTop atTop)
    (hd : Tendsto (fun g => (n g : ℝ) / g) atTop (𝓝 0))
    (r : ℕ) (I : Fin r → Set ℝ) (hI : ∀ i, MeasurableSet (I i))
    (L : ℝ) (hL : 0 ≤ L) (hIL : ∀ i, I i ⊆ Icc 0 L) :
    Tendsto (fun g => (∫⁻ X : G.Moduli g (n g) (fun _ => 0),
      (windowCount T X L I : ℝ≥0∞) ∂wpProbability G g (n g)) /
        ENNReal.ofReal (((n g : ℝ) ^ 2 / g) ^ r)) atTop
      (𝓝 (ENNReal.ofReal (∏ i, ∫ s in I i, Real.sinh (s / 2) / (8 * Real.pi ^ 2)))) := by
  have hInt := surviving_mixed_volume_integral_normalized P n hn hd r 0 I hI L hL hIL
  have hReal := (sublinear_pants_prefactor P n hn hd r).mul hInt
  have hLimit := surviving_mixed_intensity_integral_product 1 r 0 I
  simp only [one_pow, pow_zero, mul_one, Fin.prod_univ_zero, Fin.castAdd_zero] at hLimit
  have hDensity (s : ℝ) : criticalIntensityDensity 1 s =
      Real.sinh (s / 2) / (8 * Real.pi ^ 2) := by
    unfold criticalIntensityDensity
    ring
  simp only [hDensity] at hLimit
  rw [hLimit] at hReal
  have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hReal
  apply h.congr'
  filter_upwards [hn.eventually_ge_atTop (max 1 (2*r)), eventually_ge_atTop (3 : ℕ)] with g hng hg
  have hNorm : 0 < (((n g : ℝ) ^ 2 / g) ^ r) := by
    have hg0 : 0 < (g : ℝ) := by exact_mod_cast (show 0 < g by omega)
    have hn0 : 0 < (n g : ℝ) := by exact_mod_cast (show 0 < n g by omega)
    positivity
  have hv : volumeModel P g (n g - r) ≠ 0 := (volume_pos P g _ (by omega)).ne'
  rw [windowCount_probability_lintegral T MI hg (show 2*r ≤ n g by omega) L I hI hIL,
    contribution_eq P g (n g) r (by omega) I, ← ENNReal.ofReal_div_of_pos hNorm]
  change ENNReal.ofReal
    (survivingMixedPrefactor P g (n g) r 0 / (((n g : ℝ) ^ 2 / g) ^ r) *
      (survivingMixedVolumeIntegral P g (n g) r 0 I / volumeModel P g (n g - r))) = _
  apply congrArg ENNReal.ofReal
  simp only [survivingMixedPrefactor, survivingMixedCutContribution,
    Nat.sub_zero, Nat.add_zero, Nat.mul_zero]
  field_simp

/-- The normalized first moment of the full, physical two-cusp-waist
catalogue on `(0,L]`, with no restriction to a short collar window. -/
theorem sublinear_pants_waist_mean {P : PsiTheory}
    {G : WeilPeterssonGeometry.{u,v} P} {H : HyperbolicCurveGeometry.{u,v,w} G}
    (T : MulticurveTopology.{u,v,w,z} G H) (MI : MirzakhaniIntegration G H T)
    (n : ℕ → ℕ) (hn : Tendsto n atTop atTop)
    (hd : Tendsto (fun g => (n g : ℝ) / g) atTop (𝓝 0))
    (L : ℝ) (hL : 0 ≤ L) :
    Tendsto (fun g => (∫⁻ X : G.Moduli g (n g) (fun _ => 0),
      (H.pantsCount X L : ℝ≥0∞) ∂wpProbability G g (n g)) /
        ENNReal.ofReal ((n g : ℝ) ^ 2 / g)) atTop
      (𝓝 (ENNReal.ofReal (∫ s in Ioc 0 L, Real.sinh (s / 2) / (8 * Real.pi ^ 2)))) := by
  simpa only [windowCount_one_eq_pantsCount T, pow_one, Fin.prod_univ_one] using
    sublinear_disjoint_waist_moments T MI n hn hd 1 (fun _ => Ioc 0 L)
      (fun _ => measurableSet_Ioc) L hL (fun _ _ hs => ⟨hs.1.le, hs.2⟩)

open WP.V5.Stage1.PantsEnergy WP.V5.Stage1.LocalizedLowerCount
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next
open WP.V5.Spectral.FunnelEnergyProof

set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
/-- Evaluation of ν* on the source energy prefix with the actual waist
cutoff, including the endpoint t = 0. -/
theorem fixedEnergyLimitMeasure_prefix (F : ActualFunnelFamily)
    (t : ActualOperator.LowEnergy) :
    fixedEnergyLimitMeasure F (Iic t) = ENNReal.ofReal
      (∫ s in Ioc 0 (energyHomeomorph.symm t : ℝ), Real.sinh (s / 2) / (8 * Real.pi ^ 2)) := by
  let L : ℝ := (energyHomeomorph.symm t : ℝ)
  let ρ : ℝ → ℝ := fun s => Real.sinh (s / 2) / (8 * Real.pi ^ 2)
  let E : Set Waist := fixedEnergyToSpectrum F ⁻¹' Iic t
  have hE : ((fun s : Waist => s.val) '' E) = Ioc 0 L := by
    ext s
    constructor
    · rintro ⟨u, hu, rfl⟩
      refine ⟨u.property, ?_⟩
      change fixedEnergyToSpectrum F u ≤ t at hu
      rw [fixedEnergyToSpectrum_eq] at hu
      change energyOrderIso ⟨u.val, u.property.le⟩ ≤ t at hu
      exact (energyOrderIso.le_symm_apply
        (x := ⟨u.val, u.property.le⟩) (y := t)).mpr hu
    · intro hs
      refine ⟨⟨s, hs.1⟩, ?_, rfl⟩
      change fixedEnergyToSpectrum F ⟨s, hs.1⟩ ≤ t
      rw [fixedEnergyToSpectrum_eq]
      change energyOrderIso ⟨s, hs.1.le⟩ ≤ t
      exact (energyOrderIso.le_symm_apply
        (x := ⟨s, hs.1.le⟩) (y := t)).mp hs.2
  rw [fixedEnergyLimitMeasure_apply F _ measurableSet_Iic]
  change (∫⁻ s : Waist in E, ENNReal.ofReal (ρ s.val)
    ∂(volume : Measure ℝ).comap (fun s : Waist => s.val)) =
      ENNReal.ofReal (∫ s in Ioc 0 L, ρ s)
  have hSub := setLIntegral_subtype (μ := (volume : Measure ℝ)) (s := Ioi (0 : ℝ))
    measurableSet_Ioi E (fun s => ENNReal.ofReal (ρ s))
  change (∫⁻ s : Waist in E, ENNReal.ofReal (ρ s.val)
    ∂(volume : Measure ℝ).comap (fun s : Waist => s.val)) = _ at hSub
  rw [hSub]
  change (∫⁻ s in ((fun u : Waist => u.val) '' E), ENNReal.ofReal (ρ s)) = _
  rw [hE]
  have hρ : Continuous ρ := (Real.continuous_sinh.comp (continuous_id.div_const 2)).div_const _
  have hint : IntegrableOn ρ (Ioc 0 L) := (hρ.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  exact (ofReal_integral_eq_lintegral_ofReal hint
    ((ae_restrict_mem measurableSet_Ioc).mono (fun s hs => by
      exact div_nonneg (Real.sinh_nonneg_iff.mpr (by linarith [hs.1])) (by positivity)))).symm

/-- The first moment of the actual energy-count variable Z_X(t) in (V.3),
against the very same limit measure of (19.1). -/
theorem sublinear_pants_energy_mean {P : PsiTheory}
    {G : WeilPeterssonGeometry.{u,v} P} {H : HyperbolicCurveGeometry.{u,v,w} G}
    (T : MulticurveTopology.{u,v,w,z} G H) (MI : MirzakhaniIntegration G H T)
    (F : ActualFunnelFamily) (n : ℕ → ℕ) (hn : Tendsto n atTop atTop)
    (hd : Tendsto (fun g => (n g : ℝ) / g) atTop (𝓝 0)) (t : ActualOperator.LowEnergy) :
    Tendsto (fun g => (∫⁻ X : G.Moduli g (n g) (fun _ => 0),
      (pantsEnergyCount H X t.val : ℝ≥0∞) ∂wpProbability G g (n g)) /
        ENNReal.ofReal ((n g : ℝ) ^ 2 / g)) atTop
      (𝓝 (fixedEnergyLimitMeasure F (Iic t))) := by
  rw [fixedEnergyLimitMeasure_prefix]
  have hCount {g m : ℕ} (X : G.Moduli g m (fun _ => 0)) :
      (pantsEnergyCount H X t.val : ℝ≥0∞) = (H.pantsCount X (energyHomeomorph.symm t) : ℝ≥0∞) :=
    (pantsEnergyPointMeasure_count H X t).symm.trans (pantsEnergyPointMeasure_prefix H X t)
  simp_rw [hCount]
  exact sublinear_pants_waist_mean T MI n hn hd (energyHomeomorph.symm t)
    (energyHomeomorph.symm t).property

end WP.V5.Stage1.FixedEnergy
