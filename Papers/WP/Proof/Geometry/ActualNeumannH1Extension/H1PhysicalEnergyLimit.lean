import Papers.WP.Proof.Geometry.ActualNeumannH1Extension.OriginalH1PartialSums

/-! The genuine physical Dirichlet energy survives the constructed H1 limit.
This is Fatou applied to actual differential fields, not a new energy field
or a promise about the desired extension. -/

noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal

namespace WP.V5.Stage1.FermiCollar

open ClassicalTargets

def cylinderWeakPhysicalDensity (ell : ℝ) (gx gy : Plane → ℂ) (p : Plane) : ℝ :=
  ell * Real.cosh p.1 * ‖gx p‖ ^ 2 + (ell * Real.cosh p.1)⁻¹ * ‖gy p‖ ^ 2

theorem cylinderWeakPhysicalDensity_nonneg (ell : ℝ) (hell : 0 < ell)
    (gx gy : Plane → ℂ) (p : Plane) : 0 ≤ cylinderWeakPhysicalDensity ell gx gy p := by
  unfold cylinderWeakPhysicalDensity
  positivity

theorem cylinderWeakPhysicalDensity_continuous (ell : ℝ) (hell : ell ≠ 0)
    (gx gy : Plane → ℂ) (hx : Continuous gx) (hy : Continuous gy) :
    Continuous (cylinderWeakPhysicalDensity ell gx gy) :=
  ((continuous_const.mul (Real.continuous_cosh.comp continuous_fst)).mul (hx.norm.pow 2)).add
    (((continuous_conformal_density ell hell).comp continuous_fst).mul (hy.norm.pow 2))

theorem cylinderWeakPhysicalDensity_integrable (ell lo hi : ℝ) (hell : ell ≠ 0)
    (gx gy : Plane → ℂ) (hx : Continuous gx) (hy : Continuous gy) :
    Integrable (cylinderWeakPhysicalDensity ell gx gy) (modeCellMeasure lo hi) :=
  ((cylinderWeakPhysicalDensity_continuous ell hell gx gy hx hy).continuousOn.integrableOn_compact
    (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioo_subset_Icc_self (Subset.refl _))

theorem cylinder_C1_physical_energy (ell lo hi : ℝ) (hell : ell ≠ 0) (hlo : lo ≤ hi)
    (v : Plane → ℂ) (hv : ContDiff ℝ 1 v) :
    (∫ p, cylinderWeakPhysicalDensity ell (cylinderDX v) (cylinderDY v) p
      ∂modeCellMeasure lo hi) = physicalCylinderEnergy ell lo hi v := by
  have hx : Continuous (cylinderDX v) :=
    (hv.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hy : Continuous (cylinderDY v) :=
    (hv.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hInt := cylinderWeakPhysicalDensity_integrable ell lo hi hell _ _ hx hy
  unfold modeCellMeasure at hInt ⊢
  rw [Measure.volume_eq_prod] at hInt ⊢
  rw [setIntegral_prod _ hInt]
  simp_rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  rw [show volume.restrict (Ioo lo hi) = volume.restrict (Ioc lo hi) from
    restrict_Ioo_eq_restrict_Ioc, ← intervalIntegral.integral_of_le hlo]
  unfold physicalCylinderEnergy
  apply intervalIntegral.integral_congr
  intro r _
  apply intervalIntegral.integral_congr
  intro theta _
  unfold cylinderWeakPhysicalDensity cylinderDX cylinderDY
  dsimp only
  rw [original_radial_slice_deriv v hv, original_angular_slice_deriv v hv]

theorem H1_limit_physical_energy_bound (ell lo hi B : ℝ) (hell : 0 < ell) (hlo : lo ≤ hi)
    (seq : ℕ → Plane → ℂ) (hsmooth : smoothCylinderSequence seq)
    (f gx gy : Plane → ℂ) (hconv : cylinderH1Converges lo hi seq f gx gy)
    (hbound : ∀ n, physicalCylinderEnergy ell lo hi (seq n) ≤ B) :
    (∫⁻ p, ENNReal.ofReal (cylinderWeakPhysicalDensity ell gx gy p)
      ∂modeCellMeasure lo hi) ≤ ENNReal.ofReal B := by
  have hx0 : Tendsto (fun n => eLpNorm (cylinderDX (seq n) - gx) 2
      (modeCellMeasure lo hi)) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hconv
    · exact Eventually.of_forall (fun _ => bot_le)
    · apply Eventually.of_forall
      intro n
      change _ ≤ _ + _ + _
      exact le_trans (le_add_left le_rfl) (le_add_right le_rfl)
  have hy0 : Tendsto (fun n => eLpNorm (cylinderDY (seq n) - gy) 2
      (modeCellMeasure lo hi)) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hconv
    · exact Eventually.of_forall (fun _ => bot_le)
    · exact Eventually.of_forall (fun _ => le_add_left le_rfl)
  obtain ⟨ns, hns, hx⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) hx0).exists_seq_tendsto_ae
  obtain ⟨ms, hms, hy⟩ :=
    ((tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) hy0).comp
      hns.tendsto_atTop).exists_seq_tendsto_ae
  let D : ℕ → Plane → ℝ≥0∞ := fun n p => ENNReal.ofReal
    (cylinderWeakPhysicalDensity ell (cylinderDX (seq (ns (ms n))))
      (cylinderDY (seq (ns (ms n)))) p)
  have hDmeas (n : ℕ) : Measurable (D n) := by
    apply Measurable.ennreal_ofReal
    exact (cylinderWeakPhysicalDensity_continuous ell hell.ne' _ _
      (((hsmooth (ns (ms n))).1.continuous_fderiv (by norm_num)).clm_apply continuous_const)
      (((hsmooth (ns (ms n))).1.continuous_fderiv (by norm_num)).clm_apply
        continuous_const)).measurable
  have hlim : ∀ᵐ p ∂modeCellMeasure lo hi,
      liminf (fun n => D n p) atTop = ENNReal.ofReal
        (cylinderWeakPhysicalDensity ell gx gy p) := by
    filter_upwards [hx, hy] with p hx hy
    have hx' := hx.comp hms.tendsto_atTop
    exact (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (((hx'.norm.pow 2).const_mul (ell * Real.cosh p.1)).add
        ((hy.norm.pow 2).const_mul (ell * Real.cosh p.1)⁻¹))).liminf_eq
  have hb (n : ℕ) : (∫⁻ p, D n p ∂modeCellMeasure lo hi) ≤ ENNReal.ofReal B := by
    let w := seq (ns (ms n))
    have hw : ContDiff ℝ 1 w := (hsmooth (ns (ms n))).1
    have hxw : Continuous (cylinderDX w) :=
      (hw.continuous_fderiv (by norm_num)).clm_apply continuous_const
    have hyw : Continuous (cylinderDY w) :=
      (hw.continuous_fderiv (by norm_num)).clm_apply continuous_const
    change (∫⁻ p, ENNReal.ofReal (cylinderWeakPhysicalDensity ell
      (cylinderDX w) (cylinderDY w) p) ∂modeCellMeasure lo hi) ≤ _
    rw [← ofReal_integral_eq_lintegral_ofReal
      (cylinderWeakPhysicalDensity_integrable ell lo hi hell.ne' _ _ hxw hyw)
      (Eventually.of_forall (cylinderWeakPhysicalDensity_nonneg ell hell _ _)),
      cylinder_C1_physical_energy ell lo hi hell.ne' hlo w hw]
    exact ENNReal.ofReal_le_ofReal (hbound (ns (ms n)))
  rw [← lintegral_congr_ae hlim]
  exact (lintegral_liminf_le hDmeas).trans
    (liminf_le_of_frequently_le' (Eventually.of_forall hb).frequently)

end WP.V5.Stage1.FermiCollar
