import Papers.WP.Proof.Spectral.CriticalMatching.CuspFourier.AnnularFourierIntegral
import Papers.WP.Proof.Geometry.ActualFramedCyclicWeak.ActualMoebiusWeakEnergy
import Papers.WP.Proof.Geometry.ActualDomainWeakDensity.ActualInjectiveEnergyBudget
import Papers.WP.Proof.Geometry.ActualStarHarmonicTrial.ActualWholeWeakDensity
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicSmoothLimit
import Papers.WP.Proof.Spectral.ActualGeneralCuspNorm.Source
import Papers.WP.Proof.Spectral.CriticalMatching.CuspFourier.WeakAngularPoincare
import Mathlib.Analysis.Calculus.Deriv.Prod

noncomputable section
set_option autoImplicit false

open Filter MeasureTheory Set
open scoped UpperHalfPlane MatrixGroups ENNReal Topology

namespace WP.V5.Stage1.CuspFourier

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.V5.Task2.CriticalMoving WP.V5.Stage1.FermiCollar WP.V5.Stage1.FermiCollar.ClassicalTargets

/-- Physical-height Lebesgue measure for the normalized angular period. -/
def angularBandMeasure (a b : ℝ) : Measure Plane :=
  (volume.restrict (Ioc (0 : ℝ) 1)).prod (volume.restrict (Icc a b))

private theorem angularBandMeasure_eq (a b : ℝ) :
    angularBandMeasure a b = (volume : Measure Plane).restrict (Ico (0 : ℝ) 1 ×ˢ Icc a b) := by
  unfold angularBandMeasure
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, restrict_Ioc_eq_restrict_Icc,
    restrict_Ico_eq_restrict_Icc]

theorem angularBandMeasure_le {a : ℝ} (b : ℝ) (ha : 0 < a) :
    angularBandMeasure a b ≤ volume.restrict upperPlane := by
  rw [angularBandMeasure_eq]
  exact Measure.restrict_mono (fun _ hp => ha.trans_le hp.2.1) le_rfl

private theorem physicalBand_coordinates_preserves (a b : ℝ) (ha : 0 < a) :
    MeasurePreserving (fun z : ℍ => (z.re, z.im)) (volume.restrict (physicalPeriodBand a b))
      ((angularBandMeasure a b).withDensity (fun p : Plane => ENNReal.ofReal (1 / p.2 ^ 2))) := by
  refine ⟨by fun_prop, ?_⟩
  simpa only [angularBandMeasure_eq, Measure.volume_eq_prod] using physical_period_area_map a b ha

private theorem physicalBand_coordinates_embedding : MeasurableEmbedding (fun z : ℍ => (z.re, z.im)) :=
  Complex.measurableEquivRealProd.measurableEmbedding.comp UpperHalfPlane.isOpenEmbedding_coe.measurableEmbedding

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
theorem actual_cusp_full_weak_gradient (P : SL(2, ℝ))
    {f : ActualPDE.Surface Γ → ℂ} {gx gy : Plane → ℂ} (hgrad : IsWeakGradient Γ f gx gy) :
    WeakGradientOn upperPlane (planeLift Γ f ∘ moebiusPlane P)
      (moebiusWeakGradientX P⁻¹ gx gy) (moebiusWeakGradientY P⁻¹ gx gy) := by
  have hO : IsOpen upperPlane := isOpen_lt continuous_const continuous_snd
  have hW := actual_moebius_weakGradient_transport P⁻¹ hO Subset.rfl _ _ _ hgrad
  rw [show framedOpenSet P⁻¹ upperPlane = upperPlane from
    Set.inter_eq_left.mpr (fun p hp => by
      simp only [Set.mem_preimage, inv_inv]; exact moebiusPlane_maps_upper P hp), inv_inv] at hW
  exact hW

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
/-- The hyperbolic area density cancels the `y²` in the original cotangent
energy on the physical period band. -/
theorem actual_framed_period_band_energy_eq (P : SL(2, ℝ)) (a b : ℝ) (ha : 0 < a)
    {f : ActualPDE.Surface Γ → ℂ} {gx gy : Plane → ℂ} (hgrad : IsWeakGradient Γ f gx gy) :
    (∫⁻ p, ENNReal.ofReal (‖moebiusWeakGradientX P⁻¹ gx gy p‖ ^ 2 +
      ‖moebiusWeakGradientY P⁻¹ gx gy p‖ ^ 2) ∂angularBandMeasure a b) =
      actualWeakPieceEnergy (framedPhysicalBand P a b) gx gy := by
  let Dx := moebiusWeakGradientX P⁻¹ gx gy
  let Dy := moebiusWeakGradientY P⁻¹ gx gy
  let D (p : Plane) := ‖Dx p‖ ^ 2 + ‖Dy p‖ ^ 2
  let F (p : Plane) := ENNReal.ofReal (p.2 ^ 2 * D p)
  have hweak := actual_cusp_full_weak_gradient Γ P hgrad
  have hDx := hweak.2.1.aestronglyMeasurable.mono_measure (angularBandMeasure_le b ha)
  have hDy := hweak.2.2.1.aestronglyMeasurable.mono_measure (angularBandMeasure_le b ha)
  have hF : AEMeasurable F (angularBandMeasure a b) :=
    (measurable_snd.aemeasurable.pow_const 2 |>.mul ((hDx.norm.pow 2).add (hDy.norm.pow 2)).aemeasurable).ennreal_ofReal
  have hW : AEMeasurable (fun p : Plane => ENNReal.ofReal (1 / p.2 ^ 2)) (angularBandMeasure a b) :=
    (by fun_prop : Measurable (fun p : Plane => ENNReal.ofReal (1 / p.2 ^ 2))).aemeasurable
  calc
    _ = ∫⁻ p, F p ∂(angularBandMeasure a b).withDensity
        (fun p : Plane => ENNReal.ofReal (1 / p.2 ^ 2)) := by
      rw [lintegral_withDensity_eq_lintegral_mul₀ hW hF]
      apply lintegral_congr_ae
      rw [angularBandMeasure_eq]
      filter_upwards [ae_restrict_mem (measurableSet_Ico.prod measurableSet_Icc)] with p hp
      have hy : 0 < p.2 := ha.trans_le hp.2.1
      change ENNReal.ofReal (D p) =
        ENNReal.ofReal (1 / p.2 ^ 2) * ENNReal.ofReal (p.2 ^ 2 * D p)
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      field_simp
    _ = actualWeakPieceEnergy (physicalPeriodBand a b) Dx Dy := by
      exact ((physicalBand_coordinates_preserves a b ha).lintegral_comp_emb
        physicalBand_coordinates_embedding F).symm
    _ = _ := by
      unfold framedPhysicalBand
      have he := actual_framed_weak_piece_energy P⁻¹
        ((fun z : ℍ => P • z) '' physicalPeriodBand a b) gx gy
      rw [image_image] at he
      simpa only [inv_smul_smul, Set.image_id'] using he

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
/-- The exact energy identity bounds the angular component on the band. -/
theorem actual_framed_period_band_angular_energy_le (P : SL(2, ℝ)) (a b : ℝ) (ha : 0 < a)
    {f : ActualPDE.Surface Γ → ℂ} {gx gy : Plane → ℂ} (hgrad : IsWeakGradient Γ f gx gy) :
    (∫⁻ p, ENNReal.ofReal (‖moebiusWeakGradientX P⁻¹ gx gy p‖ ^ 2)
      ∂angularBandMeasure a b) ≤ actualWeakPieceEnergy (framedPhysicalBand P a b) gx gy := by
  rw [← actual_framed_period_band_energy_eq Γ P a b ha hgrad]
  exact lintegral_mono (fun p => ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (sq_nonneg _)))

private theorem angularBandMeasure_le_scaled_area (a b : ℝ) (ha : 0 < a) :
    angularBandMeasure a b ≤ ENNReal.ofReal (b ^ 2) •
      (angularBandMeasure a b).withDensity (fun p : Plane => ENNReal.ofReal (1 / p.2 ^ 2)) := by
  let μ := angularBandMeasure a b
  let w := fun p : Plane => ENNReal.ofReal (1 / p.2 ^ 2)
  have hw : Measurable w := by dsimp [w]; fun_prop
  have hpoint : (fun _ : Plane => (1 : ℝ≥0∞)) ≤ᵐ[μ] fun p => ENNReal.ofReal (b ^ 2) * w p := by
    rw [show μ = volume.restrict (Ico (0 : ℝ) 1 ×ˢ Icc a b) from angularBandMeasure_eq a b]
    filter_upwards [ae_restrict_mem (measurableSet_Ico.prod measurableSet_Icc)] with p hp
    have hy : 0 < p.2 := ha.trans_le hp.2.1
    have hyb : p.2 ^ 2 ≤ b ^ 2 := by gcongr; exact hp.2.2
    change (1 : ℝ≥0∞) ≤ ENNReal.ofReal (b ^ 2) * ENNReal.ofReal (1 / p.2 ^ 2)
    rw [← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    rw [mul_one_div]
    exact (le_div_iff₀ (sq_pos_of_pos hy)).mpr (by simpa only [one_mul] using hyb)
  calc
    μ = μ.withDensity (fun _ => (1 : ℝ≥0∞)) := (withDensity_one (μ := μ)).symm
    _ ≤ μ.withDensity (fun p => ENNReal.ofReal (b ^ 2) * w p) := withDensity_mono hpoint
    _ = _ := withDensity_smul _ hw

/-- The exact physical chart transfers the actual L² functions to the finite
flat period band, with a factor controlled solely by the largest height. -/
theorem actual_cusp_pullback_band_L2 (C : Cusps.CuspAtlas Γ) (j : Fin C.count)
    (a b : ℝ) (ha : 1 / (2 * Real.sinh (1 / 4)) < a)
    (f : ActualPDE.Surface Γ → ℂ) (hf : MemLp f 2 (ActualPDE.surfaceArea Γ)) :
    let F := fun p : Plane => Cusps.pullback C f j p.1 p.2
    MemLp F 2 (angularBandMeasure a b) ∧
      eLpNorm F 2 (angularBandMeasure a b) ≤ ENNReal.ofReal (b ^ 2) ^ (1 / 2 : ℝ) *
        eLpNorm f 2 (ActualPDE.surfaceArea Γ) := by
  let F := fun p : Plane => Cusps.pullback C f j p.1 p.2
  let μ := angularBandMeasure a b
  let μw := μ.withDensity (fun p : Plane => ENNReal.ofReal (1 / p.2 ^ 2))
  let A := physicalCuspAnnulus Γ (C.scaling j) a b
  let π := fun z : ℍ => OrbitSurface.projection Γ (C.scaling j • z)
  have ha0 : 0 < a := lt_trans (by positivity : 0 < 1 / (2 * Real.sinh (1 / 4))) ha
  have hCoord : MeasurePreserving (fun z : ℍ => (z.re, z.im))
      (volume.restrict (physicalPeriodBand a b)) μw := physicalBand_coordinates_preserves a b ha0
  have hMP := (physical_annulus_measure_dictionary Γ (C.generator j)
    (atlas_generator_primitive Γ C j) (C.scaling j) (atlas_generator_signed_frame Γ C j) a b ha).2.2
  have hfA : MemLp f 2 ((ActualPDE.surfaceArea Γ).restrict A) :=
    hf.mono_measure Measure.restrict_le_self
  have hEq : F ∘ (fun z : ℍ => (z.re, z.im)) = f ∘ π :=
    funext fun z => atlas_pullback_physical Γ C f j z
  have hMF : MemLp F 2 μw := by
    rw [← hCoord.map_eq, physicalBand_coordinates_embedding.memLp_map_measure_iff, hEq]
    exact hfA.comp_measurePreserving hMP
  have hμ := angularBandMeasure_le_scaled_area a b ha0
  refine ⟨hMF.of_measure_le_smul ENNReal.ofReal_ne_top hμ, ?_⟩
  calc
    _ ≤ ENNReal.ofReal (b ^ 2) ^ (1 / 2 : ℝ) * eLpNorm F 2 μw := by
      change eLpNorm F 2 μ ≤ ENNReal.ofReal (b ^ 2) ^ (1 / 2 : ℝ) * eLpNorm F 2 μw
      have hN := eLpNorm_le_of_measure_le_smul (p := 2) (f := F) hμ
      simpa [μw, μ, ENNReal.smul_def, smul_eq_mul, ENNReal.toReal_div] using hN
    _ = ENNReal.ofReal (b ^ 2) ^ (1 / 2 : ℝ) * eLpNorm f 2 ((ActualPDE.surfaceArea Γ).restrict A) := by
      congr 1
      rw [← hCoord.map_eq, physicalBand_coordinates_embedding.eLpNorm_map_measure, hEq,
        eLpNorm_comp_measurePreserving hfA.aestronglyMeasurable hMP]
    _ ≤ _ := by
      have he := eLpNorm_mono_measure (p := 2) f
        (show (ActualPDE.surfaceArea Γ).restrict A ≤ ActualPDE.surfaceArea Γ from Measure.restrict_le_self)
      gcongr

theorem actual_cusp_band_squareMass_eq (C : Cusps.CuspAtlas Γ) (j : Fin C.count)
    (a b : ℝ) (ha : 1 / (2 * Real.sinh (1 / 4)) < a)
    (f : ActualPDE.Surface Γ → ℂ) (hf : MemLp f 2 (ActualPDE.surfaceArea Γ)) :
    (∫⁻ x in physicalCuspAnnulus Γ (C.scaling j) a b, ENNReal.ofReal (‖f x‖ ^ 2)
      ∂ActualPDE.surfaceArea Γ) =
      ∫⁻ p, ENNReal.ofReal (1 / p.2 ^ 2) *
        ENNReal.ofReal (‖Cusps.pullback C f j p.1 p.2‖ ^ 2) ∂angularBandMeasure a b := by
  let A := physicalCuspAnnulus Γ (C.scaling j) a b
  let μ := angularBandMeasure a b
  let F := fun p : Plane => ENNReal.ofReal (‖Cusps.pullback C f j p.1 p.2‖ ^ 2)
  let G := fun x => ENNReal.ofReal (‖f x‖ ^ 2)
  let π := fun z : ℍ => OrbitSurface.projection Γ (C.scaling j • z)
  let w := fun p : Plane => ENNReal.ofReal (1 / p.2 ^ 2)
  have ha0 : 0 < a := lt_trans (by positivity : 0 < 1 / (2 * Real.sinh (1 / 4))) ha
  have hCoord := physicalBand_coordinates_preserves a b ha0
  have hMP := (physical_annulus_measure_dictionary Γ (C.generator j)
    (atlas_generator_primitive Γ C j) (C.scaling j) (atlas_generator_signed_frame Γ C j) a b ha).2.2
  have hF : AEMeasurable F μ :=
    ((actual_cusp_pullback_band_L2 Γ C j a b ha f hf).1.aemeasurable.norm.pow_const 2).ennreal_ofReal
  have hG : AEMeasurable G ((ActualPDE.surfaceArea Γ).restrict A) :=
    (hf.aemeasurable.norm.pow_const 2).ennreal_ofReal.restrict
  calc
    _ = ∫⁻ z in physicalPeriodBand a b, G (π z) := by
      have h := lintegral_map' (hMP.map_eq.symm ▸ hG) hMP.measurable.aemeasurable
      rw [hMP.map_eq] at h
      exact h
    _ = ∫⁻ z in physicalPeriodBand a b, F (z.re, z.im) := by
      apply lintegral_congr
      intro z
      simp only [F, G, π, atlas_pullback_physical]
    _ = ∫⁻ p, F p ∂μ.withDensity w :=
      hCoord.lintegral_comp_emb physicalBand_coordinates_embedding F
    _ = _ := by
      have hw : Measurable w := by dsimp [w]; fun_prop
      exact lintegral_withDensity_eq_lintegral_mul₀ hw.aemeasurable hF

/-- On a deep period band the original quotient projection is injective,
so its actual Dirichlet energy is bounded by the full surface energy. -/
theorem actual_cusp_period_band_piece_energy_le (C : Cusps.CuspAtlas Γ) (j : Fin C.count)
    (a b : ℝ) (ha : 1 / (2 * Real.sinh (1 / 4)) < a)
    {f : ActualPDE.Surface Γ → ℂ} {gx gy : Plane → ℂ} (hgrad : IsWeakGradient Γ f gx gy) :
    actualWeakPieceEnergy (framedPhysicalBand (C.scaling j) a b) gx gy ≤ weakEnergy Γ f := by
  let P := C.scaling j
  let S := framedPhysicalBand P a b
  have hS : MeasurableSet S := (Homeomorph.smul P : ℍ ≃ₜ ℍ).measurableEmbedding.measurableSet_image.mpr
    (measurableSet_physicalPeriodBand a b)
  have hp := atlas_generator_primitive Γ C j
  have hInj : InjOn (OrbitSurface.projection Γ) S :=
    (projection_injOn_cuspPeriodStrip Γ (C.generator j) hp.1 hp.2.1 hp.2.2 P 1 (1/4)
      (by norm_num) (by norm_num) le_rfl (atlas_generator_signed_frame Γ C j)).mono
      (physicalPeriodBand_subset_quarter P a b ha)
  rw [weakEnergy_eq_gradientEnergy Γ hgrad]
  exact actual_injective_lintegral_le_fundamentalDomain Γ S hS hInj _
    (actual_whole_weak_density_aemeasurable Γ f gx gy hgrad)
    (actual_whole_weak_density_deck_invariant Γ f gx gy hgrad)

private theorem actual_cusp_weak_derivative_bound (C : Cusps.CuspAtlas Γ) (j : Fin C.count)
    (a b : ℝ) (ha : 1 / (2 * Real.sinh (1 / 4)) < a)
    {f : ActualPDE.Surface Γ → ℂ} {gx gy : Plane → ℂ} (hgrad : IsWeakGradient Γ f gx gy) :
    let D := moebiusWeakGradientX (C.scaling j)⁻¹ gx gy
    AEStronglyMeasurable D (angularBandMeasure a b) ∧
      eLpNorm D 2 (angularBandMeasure a b) ^ (2 : ℕ) ≤ weakEnergy Γ f := by
  let P := C.scaling j
  let D := moebiusWeakGradientX P⁻¹ gx gy
  have ha0 : 0 < a := lt_trans (by positivity : 0 < 1 / (2 * Real.sinh (1 / 4))) ha
  have hm : AEStronglyMeasurable D (angularBandMeasure a b) :=
    (actual_cusp_full_weak_gradient Γ P hgrad).2.1.aestronglyMeasurable.mono_measure
      (angularBandMeasure_le b ha0)
  refine ⟨hm, ?_⟩
  change eLpNorm D 2 (angularBandMeasure a b) ^ (2 : ℕ) ≤ weakEnergy Γ f
  have hnorm : eLpNorm D 2 (angularBandMeasure a b) ^ (2 : ℕ) =
      ∫⁻ p, ENNReal.ofReal (‖D p‖ ^ 2) ∂angularBandMeasure a b := by
    simpa [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm] using
      eLpNorm_nnreal_pow_eq_lintegral (p := (2 : NNReal)) (by norm_num) hm
  rw [hnorm]
  exact (actual_framed_period_band_angular_energy_le Γ P a b ha0 hgrad).trans
    (actual_cusp_period_band_piece_energy_le Γ C j a b ha hgrad)

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
theorem ambient_planeLift_sub (f g : ActualPDE.Surface Γ → ℂ) :
    planeLift Γ (f - g) = planeLift Γ f - planeLift Γ g := by
  funext p
  by_cases hp : 0 < p.2 <;> simp [planeLift, ActualPDE.zeroExtendedLift, hp]

private theorem framed_derivative_sub (P : SL(2, ℝ)) (gx gy hx hy : Plane → ℂ) :
    moebiusWeakGradientX P (gx - hx) (gy - hy) =
      moebiusWeakGradientX P gx gy - moebiusWeakGradientX P hx hy := by
  funext p
  simp only [moebiusWeakGradientX, coordinateCotangent_apply, Pi.sub_apply, smul_sub]
  abel

private theorem smooth_ambient_angular_derivative_ae (C : Cusps.CuspAtlas Γ) (j : Fin C.count)
    (a b : ℝ) (ha : 0 < a) (f : ActualPDE.Surface Γ → ℂ)
    (hf : ActualPDE.IsSmoothSquareIntegrable Γ f) :
    (fun p : Plane => deriv (fun x => Cusps.pullback C f j x p.2) p.1)
      =ᵐ[angularBandMeasure a b] moebiusWeakGradientX (C.scaling j)⁻¹
        (fun p => fderiv ℝ (planeLift Γ f) p (1, 0))
        (fun p => fderiv ℝ (planeLift Γ f) p (0, 1)) := by
  let P := C.scaling j
  let u := planeLift Γ f ∘ moebiusPlane P
  let fx := fun p => fderiv ℝ (planeLift Γ f) p (1, 0)
  let fy := fun p => fderiv ℝ (planeLift Γ f) p (0, 1)
  have hO : IsOpen upperPlane := isOpen_lt continuous_const continuous_snd
  have hFC : ContDiffOn ℝ 1 u upperPlane :=
    (actual_smooth_plane_C1 Γ f hf).comp (contDiffOn_moebiusPlane P) (moebiusPlane_maps_upper P)
  have hWeak : WeakGradientOn upperPlane u (moebiusWeakGradientX P⁻¹ fx fy)
      (moebiusWeakGradientY P⁻¹ fx fy) :=
    actual_cusp_full_weak_gradient Γ P (actual_C1_plane_weak_gradient Γ f
      (actual_smooth_plane_C1 Γ f hf))
  have he := (weakGradientOn_unique hO (weakGradientOn_of_C1 hO u hFC) hWeak).1.filter_mono
    (ae_mono (angularBandMeasure_le b ha))
  refine EventuallyEq.trans ?_ he
  rw [angularBandMeasure_eq]
  apply ae_restrict_of_forall_mem (measurableSet_Ico.prod measurableSet_Icc)
  intro p hp
  have hy : 0 < p.2 := ha.trans_le hp.2.1
  have hEq : (fun x => Cusps.pullback C f j x p.2) = fun x => u (x, p.2) := by
    funext x
    let z : ℍ := ⟨⟨x, p.2⟩, hy⟩
    change Cusps.pullback C f j z.re z.im = planeLift Γ f (moebiusPlane P (z.re, z.im))
    rw [atlas_pullback_physical, moebiusPlane_actual]
    exact (actual_complex_lift_projection Γ f (P • z)).symm
  have hn : HasDerivAt (fun x : ℝ => (x, p.2)) (1, 0) p.1 :=
    (hasDerivAt_id p.1).prodMk (hasDerivAt_const _ _)
  have hDiff : DifferentiableAt ℝ u p :=
    (hFC.differentiableOn (by norm_num)).differentiableAt (hO.mem_nhds hy)
  change deriv (fun x => Cusps.pullback C f j x p.2) p.1 = fderiv ℝ u p (1, 0)
  rw [hEq]
  exact (hDiff.hasFDerivAt.comp_hasDerivAt p.1 hn).deriv

theorem angular_memLp_of_sq_le {μ : Measure Plane} {D : Plane → ℂ}
    {E : ℝ≥0∞} (hE : E < ⊤)
    (h : eLpNorm D 2 μ ^ (2 : ℕ) ≤ E) : MemLp D 2 μ := by
  rw [memLp_iff]
  refine lt_top_iff_ne_top.mpr ?_
  intro ht
  rw [ht] at h
  exact hE.not_ge (by simpa using h)

theorem sq_le_tendsto_zero {a e : ℕ → ℝ≥0∞}
    (he : Tendsto e atTop (𝓝 0)) (ha : ∀ n, a n ^ (2 : ℕ) ≤ e n) :
    Tendsto a atTop (𝓝 0) := by
  have hsq : Tendsto (fun n => a n ^ (2 : ℕ)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
      (Eventually.of_forall fun _ => bot_le) (Eventually.of_forall ha)
  convert hsq.ennrpow_const (1 / 2 : ℝ) using 1
  · funext n
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  · norm_num

private theorem actual_angular_band_approximation (C : Cusps.CuspAtlas Γ) (j : Fin C.count)
    (a b : ℝ) (ha : 1 / (2 * Real.sinh (1 / 4)) < a)
    (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph Γ))
    {f : ActualPDE.Surface Γ → ℂ} (hf : MemLp f 2 (ActualPDE.surfaceArea Γ))
    {gx gy : Plane → ℂ} (hgrad : IsWeakGradient Γ f gx gy) (hE : weakEnergy Γ f < ⊤) :
    let u := fun p : Plane => Cusps.pullback C f j p.1 p.2
    let d := moebiusWeakGradientX (C.scaling j)⁻¹ gx gy
    MemLp u 2 (angularBandMeasure a b) ∧ MemLp d 2 (angularBandMeasure a b) ∧
      ∃ seq dseq : ℕ → Plane → ℂ,
        (∀ n, MemLp (seq n) 2 (angularBandMeasure a b)) ∧
        (∀ n, MemLp (dseq n) 2 (angularBandMeasure a b)) ∧
        (∀ᵐ y ∂(volume : Measure ℝ).restrict (Icc a b), ∀ n,
          ContDiff ℝ 1 (fun x => seq n (x, y)) ∧ seq n (1, y) = seq n (0, y) ∧
          ∀ x, deriv (fun t => seq n (t, y)) x = dseq n (x, y)) ∧
        Tendsto (fun n => eLpNorm (seq n - u) 2 (angularBandMeasure a b)) atTop (𝓝 0) ∧
        Tendsto (fun n => eLpNorm (dseq n - d) 2 (angularBandMeasure a b)) atTop (𝓝 0) := by
  let μ := angularBandMeasure a b
  let u := fun p : Plane => Cusps.pullback C f j p.1 p.2
  let d := moebiusWeakGradientX (C.scaling j)⁻¹ gx gy
  let v := hf.toLp f
  have ha0 : 0 < a := lt_trans (by positivity : 0 < 1 / (2 * Real.sinh (1 / 4))) ha
  have hv : WP.V5.DenseSpectral.ActualDualEnergy.energy Γ hG v < ⊤ :=
    (ApprovedClassical.actual_form_dictionary Γ hG f hf).symm ▸ hE
  obtain ⟨F, hF, _, hFE, hFM, hConv, _⟩ :=
    WP.V5.Spectral.GeneralCuspNorm.actual_original_finite_energy_compact_approximation Γ hG v hv
  let seq n := fun p : Plane => Cusps.pullback C (F n) j p.1 p.2
  let dseq n := fun p : Plane => deriv (fun x => Cusps.pullback C (F n) j x p.2) p.1
  let gxF n := fun p => fderiv ℝ (planeLift Γ (F n)) p (1, 0)
  let gyF n := fun p => fderiv ℝ (planeLift Γ (F n)) p (0, 1)
  let dF n := moebiusWeakGradientX (C.scaling j)⁻¹ (gxF n) (gyF n)
  have hweak (n : ℕ) : IsWeakGradient Γ (F n) (gxF n) (gyF n) :=
    actual_C1_plane_weak_gradient Γ _ (actual_smooth_plane_C1 Γ _ (hF n))
  have hEnergy (n : ℕ) : weakEnergy Γ (F n) < ⊤ :=
    (ApprovedClassical.actual_form_dictionary Γ hG (F n) (hF n).2) ▸ (hFE n)
  have hDe (n : ℕ) : dseq n =ᵐ[μ] dF n :=
    smooth_ambient_angular_derivative_ae Γ C j a b ha0 (F n) (hF n)
  have hD := actual_cusp_weak_derivative_bound Γ C j a b ha hgrad
  have hS (n : ℕ) : MemLp (seq n) 2 μ :=
    (actual_cusp_pullback_band_L2 Γ C j a b ha (F n) (hF n).2).1
  refine ⟨(actual_cusp_pullback_band_L2 Γ C j a b ha f hf).1,
    angular_memLp_of_sq_le hE hD.2, seq, dseq, hS, ?_, ?_, ?_, ?_⟩
  · intro n
    have hN := actual_cusp_weak_derivative_bound Γ C j a b ha (hweak n)
    have hmem : MemLp (dF n) 2 μ := angular_memLp_of_sq_le (hEnergy n) hN.2
    rw [memLp_iff, eLpNorm_congr_ae (hDe n)]
    exact hmem
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy n
    have hSlice := original_cusp_c1_angular_slice Γ C j (F n) ((hF n).1.of_le (by simp))
      (ha0.trans_le hy.1)
    exact ⟨hSlice.1, hSlice.2.1, fun _ => rfl⟩
  · have hM : Tendsto (fun n => eLpNorm (F n - f) 2 (ActualPDE.surfaceArea Γ)) atTop (𝓝 0) := by
      simpa only [v, Lp.edist_toLp_toLp] using tendsto_iff_edist_tendsto_0.mp hFM
    have hK : ENNReal.ofReal (b ^ 2) ^ (1 / 2 : ℝ) ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top
    have hlim : Tendsto (fun n => ENNReal.ofReal (b ^ 2) ^ (1 / 2 : ℝ) *
        eLpNorm (F n - f) 2 (ActualPDE.surfaceArea Γ)) atTop (𝓝 0) := by
      simpa only [mul_zero] using ENNReal.Tendsto.const_mul hM (Or.inr hK)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun _ => bot_le) (Eventually.of_forall fun n => ?_)
    have hSub : seq n - u = fun p : Plane => Cusps.pullback C (F n - f) j p.1 p.2 := by
      funext p
      by_cases hp : 0 < p.2 <;> simp [seq, u, Cusps.pullback, hp]
    rw [hSub]
    exact (actual_cusp_pullback_band_L2 Γ C j a b ha (F n - f) ((hF n).2.sub hf)).2
  · have hErr (n : ℕ) : weakEnergy Γ (f - F n) =
        WP.V5.DenseSpectral.ActualDualEnergy.energy Γ hG (v - (hF n).2.toLp (F n)) := by
      rw [← ApprovedClassical.actual_form_dictionary Γ hG _ (hf.sub (hF n).2),
        MemLp.toLp_sub]
    apply sq_le_tendsto_zero hConv
    intro n
    have hO : IsOpen upperPlane := isOpen_lt continuous_const continuous_snd
    have hW : IsWeakGradient Γ (f - F n) (gx - gxF n) (gy - gyF n) := by
      unfold IsWeakGradient
      rw [ambient_planeLift_sub]
      exact WP.Spectral.RelativeGeodesic.actual_weakGradientOn_sub hO hgrad (hweak n)
    have hNorm := (actual_cusp_weak_derivative_bound Γ C j a b ha hW).2
    change eLpNorm (moebiusWeakGradientX (C.scaling j)⁻¹ (gx - gxF n) (gy - gyF n))
      2 μ ^ (2 : ℕ) ≤ weakEnergy Γ (f - F n) at hNorm
    rw [framed_derivative_sub, hErr n] at hNorm
    rw [eLpNorm_congr_ae ((hDe n).sub EventuallyEq.rfl), eLpNorm_sub_comm]
    exact hNorm

/-- The Appendix R angular tail estimate on each original physical band.
The angular derivatives are those of the same original weak function.
The exact (b^2/(4pi^2)) bound is available before any Cheeger argument. -/
theorem actual_zero_mean_cusp_band_mass_le (C : Cusps.CuspAtlas Γ) (j : Fin C.count)
    (b H : ℝ) (hb : 0 < b) (hdeep : 1 / (2 * Real.sinh (1 / 4)) < b⁻¹)
    (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph Γ))
    {f : ActualPDE.Surface Γ → ℂ} (hf : MemLp f 2 (ActualPDE.surfaceArea Γ))
    {gx gy : Plane → ℂ} (hgrad : IsWeakGradient Γ f gx gy) (hE : weakEnergy Γ f < ⊤)
    (hzero : ∀ᵐ y ∂(volume : Measure ℝ).restrict (Ici b⁻¹),
      (∫ x, Cusps.pullback C f j x y ∂Cusps.horocycleMeasure) = 0) :
    (∫⁻ x in physicalCuspAnnulus Γ (C.scaling j) b⁻¹ H, ENNReal.ofReal (‖f x‖ ^ 2)
      ∂ActualPDE.surfaceArea Γ) ≤ ENNReal.ofReal (b ^ 2 / (4 * Real.pi ^ 2)) *
      actualWeakPieceEnergy (framedPhysicalBand (C.scaling j) b⁻¹ H) gx gy := by
  let u := fun p : Plane => Cusps.pullback C f j p.1 p.2
  let d := moebiusWeakGradientX (C.scaling j)⁻¹ gx gy
  let ν := (volume : Measure ℝ).restrict (Icc b⁻¹ H)
  let w := fun y : ℝ => ENNReal.ofReal (1 / y ^ 2)
  obtain ⟨hu, hd, seq, dseq, hs, hds, hCs, hconv, hDconv⟩ :=
    actual_angular_band_approximation Γ C j b⁻¹ H hdeep hG hf hgrad hE
  have hP := ae_weak_angular_mass_le_mean_energy ν u d seq dseq hu hd hs hds hCs hconv hDconv
  have hW : Measurable w := by dsimp [w]; fun_prop
  have hwBound : ∀ᵐ y ∂ν, w y ≤ ENNReal.ofReal (b ^ 2) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
    have hy0 : 0 < y := (inv_pos.mpr hb).trans_le hy.1
    have hbInv : y⁻¹ ≤ b := by
      simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr hb) hy.1
    apply ENNReal.ofReal_le_ofReal
    rw [one_div, ← inv_pow]
    exact pow_le_pow_left₀ (inv_nonneg.mpr hy0.le) hbInv 2
  have hzero' : ∀ᵐ y ∂ν, (∫ x in (0 : ℝ)..1, u (x, y)) = 0 := by
    have hMon : ν ≤ (volume : Measure ℝ).restrict (Ici b⁻¹) :=
      Measure.restrict_mono (fun _ hp => hp.1) le_rfl
    filter_upwards [hzero.filter_mono (ae_mono hMon)] with y hy
    rw [intervalIntegral.integral_of_le zero_le_one, restrict_Ioc_eq_restrict_Icc]
    exact hy
  have hBound := weighted_zero_angular_band_mass ν u d w hW (ENNReal.ofReal (b ^ 2))
    hwBound hu hd hP hzero'
  have hCoeff : ENNReal.ofReal (b ^ 2) * ENNReal.ofReal (((2 * Real.pi) ^ 2)⁻¹) =
      ENNReal.ofReal (b ^ 2 / (4 * Real.pi ^ 2)) := by
    rw [← ENNReal.ofReal_mul (sq_nonneg _), show (2 * Real.pi) ^ 2 = 4 * Real.pi ^ 2 by ring,
      div_eq_mul_inv]
  rw [hCoeff] at hBound
  rw [actual_cusp_band_squareMass_eq Γ C j b⁻¹ H hdeep f hf]
  apply hBound.trans
  gcongr
  exact actual_framed_period_band_angular_energy_le Γ (C.scaling j) b⁻¹ H
    (inv_pos.mpr hb) hgrad

end WP.V5.Stage1.CuspFourier
