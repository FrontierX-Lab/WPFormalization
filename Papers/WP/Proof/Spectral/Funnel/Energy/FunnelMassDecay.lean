import Papers.WP.Proof.Spectral.Funnel.Energy.ModeHalfLineMass
import Papers.WP.Proof.Spectral.Funnel.Energy.CircleParseval

/-! The complete mode sum and physical mass on an identified embedded
Fermi end give the tail estimate of (K.14). -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.Spectral.FunnelModes

open Set MeasureTheory Filter
open WP.V5.Stage1.FermiCollar WP.V5.Task2.CriticalMoving
open WP.Geometry.HyperbolicModel Axial Axial.Classification Axial.CyclicCoordinates
open scoped UpperHalfPlane MatrixGroups ENNReal

theorem conjugated_angular_mass_parseval (s : ℝ) (hs : 0 < s)
    (v : ℝ × ℝ → ℂ) (hv : Continuous v) (r : ℝ) :
    HasSum
      (fun m : ℤ => ‖Real.sqrt (s * Real.cosh r) • actualRadialCoefficient v m r‖ ^ 2)
      (s * Real.cosh r * ∫ θ in Ico (0 : ℝ) 1, ‖v (r, θ)‖ ^ 2) := by
  let w := s * Real.cosh r
  have hw : 0 ≤ w := (mul_pos hs (Real.cosh_pos r)).le
  have h := (actualCircleCoefficients_parseval (fun θ => v (r, θ))
    (hv.comp (continuous_const.prodMk continuous_id))).mul_left w
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Ico_eq_integral_Ioc] at h
  change HasSum (fun m : ℤ => ‖Real.sqrt w • actualRadialCoefficient v m r‖ ^ 2) _
  simpa only [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt hw,
    actualRadialCoefficient] using h

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- Starting from the actual injective Fermi end, the literal quotient area
integral beyond radius `a + R` is bounded by the original total mass times
the sharp factor in (K.14). The Fourier sum includes all positive, negative
and zero frequencies. -/
theorem actual_funnel_halfLine_mass_decay_of_injective_cell
    (u : ActualPDE.Surface Γ → ℂ) (k : ℝ) (hk : 0 < k)
    (hu : ActualPDE.IsEigenSection Γ (1 / 4 - k ^ 2) u) (gamma : Γ)
    (hgamma : 2 < |Matrix.trace (gamma : SL(2, ℝ)).val|) (a R : ℝ) (hR : 0 ≤ R)
    (hinj : InjOn (OrbitSurface.projection Γ)
      ((axialFermiChart (gamma : SL(2, ℝ)) hgamma).symm '' (Ioi a ×ˢ Ico (0 : ℝ) 1))) :
    let e := (axialFermiChart (gamma : SL(2, ℝ)) hgamma).symm
    (∫ z in (OrbitSurface.projection Γ '' (e '' (Ioi (a + R) ×ˢ Ico (0 : ℝ) 1))),
      ‖u z‖ ^ 2 ∂OrbitSurface.area Γ) ≤
      Real.exp (-2 * k * R) * ∫ z, ‖u z‖ ^ 2 ∂OrbitSurface.area Γ := by
  dsimp only
  let s := translationLength (gamma : SL(2, ℝ))
  let v := complexConjugatedFermiPullback Γ u (conjugator gamma hgamma) s
  let w (r : ℝ) := s * Real.cosh r
  let M (r : ℝ) := w r * ∫ θ in Ico (0 : ℝ) 1, ‖v (r, θ)‖ ^ 2
  let D (m : ℤ) (r : ℝ) := ‖Real.sqrt (w r) • actualRadialCoefficient v m r‖ ^ 2
  have hs : 0 < s := translationLength_pos _ hgamma
  have hv := (actual_fermi_pullback_contDiff Γ u _ hu (conjugator gamma hgamma) s hs).continuous
  have hsums (r : ℝ) : HasSum (fun m => D m r) (M r) :=
    conjugated_angular_mass_parseval s hs v hv r
  have hComp (r : ℝ) (hr : a ≤ r) : M (r + R) ≤ Real.exp (-2 * k * R) * M r := by
    have hSum := (hsums r).mul_left (Real.exp (-2 * k * R))
    rw [← (hsums (r + R)).tsum_eq, ← hSum.tsum_eq]
    refine (hsums (r + R)).summable.tsum_le_tsum (fun m => ?_) hSum.summable
    have hMode := (actual_eigenfunction_mode_halfLine_of_injective_cell Γ u k hk hu gamma hgamma m a hinj).2.2
      r hr R hR
    change D m (r + R) ≤ _ * D m r
    have hE : Real.exp (-k * R) ^ 2 = Real.exp (-2 * k * R) := by
      rw [pow_two, ← Real.exp_add]
      congr 1
      ring
    have hSq := pow_le_pow_left₀ (norm_nonneg _) hMode 2
    exact hSq.trans_eq (by rw [mul_pow, hE])
  have hSub : a ≤ a + R := by linarith
  have hinj' := hinj.mono (Set.image_mono (Set.prod_mono (Ioi_subset_Ioi hSub) (Subset.refl _)))
  have hInt (b : ℝ)
      (hb : InjOn (OrbitSurface.projection Γ)
        ((axialFermiChart (gamma : SL(2, ℝ)) hgamma).symm '' (Ioi b ×ˢ Ico (0 : ℝ) 1))) :
      IntegrableOn M (Ioi b) ∧
      (∫ r in Ioi b, M r) =
        ∫ z in (OrbitSurface.projection Γ '' ((axialFermiChart (gamma : SL(2, ℝ)) hgamma).symm ''
          (Ioi b ×ˢ Ico (0 : ℝ) 1))), ‖u z‖ ^ 2 ∂OrbitSurface.area Γ := by
    obtain ⟨hW, he⟩ := actual_Fermi_cell_square_mass Γ u _ hu gamma hgamma b hb
    have hf := hW.integral_prod_left
    simp_rw [integral_const_mul] at hf
    refine ⟨hf, ?_⟩
    rw [← he, integral_prod _ hW]
    simp_rw [integral_const_mul]
    rfl
  obtain ⟨hIntA, hEqA⟩ := hInt a hinj
  obtain ⟨hIntR, hEqR⟩ := hInt (a + R) hinj'
  let E := (Homeomorph.addRight R).toMeasurableEquiv
  have hVol : Measure.map E (volume : Measure ℝ) = volume :=
    (measurePreserving_add_right (volume : Measure ℝ) R).map_eq
  have hPre : E ⁻¹' Ioi (a + R) = Ioi a := by
    ext x
    change a + R < x + R ↔ a < x
    exact add_lt_add_iff_right R
  have hShift : MeasurePreserving E (volume.restrict (Ioi a)) (volume.restrict (Ioi (a + R))) := by
    refine ⟨E.measurable, ?_⟩
    have h := E.measurableEmbedding.restrict_map (volume : Measure ℝ) (Ioi (a + R))
    rw [hVol, hPre] at h
    exact h.symm
  have hShiftInt := hShift.integrable_comp_of_integrable hIntR
  have hFull : Integrable (fun z => ‖u z‖ ^ 2) (OrbitSurface.area Γ) :=
    (memLp_two_iff_integrable_sq_norm hu.1.2.aestronglyMeasurable).mp hu.1.2
  rw [← hEqR]
  calc
    _ = ∫ r in Ioi a, M (r + R) := (hShift.integral_comp E.measurableEmbedding M).symm
    _ ≤ ∫ r in Ioi a, Real.exp (-2 * k * R) * M r := by
      apply integral_mono_ae hShiftInt (hIntA.const_mul _)
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with r hr
      exact hComp r hr.le
    _ ≤ _ := by
      rw [integral_const_mul, hEqA]
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      exact setIntegral_le_integral hFull (Eventually.of_forall fun _ => sq_nonneg _)

end WP.V5.Spectral.FunnelModes
