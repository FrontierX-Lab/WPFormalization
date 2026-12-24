import Papers.WP.Proof.Spectral.Funnel.Energy.FunnelDirichletForm
import Papers.WP.Proof.Spectral.Funnel.Energy.ModeHalfLineMass
import Papers.WP.Proof.Geometry.ActualComplexHalfCollarMass.ActualFullCollarEnergy

/-! The quarter Dirichlet Rayleigh bound on the original quotient band. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0

namespace WP.V5.Spectral.FunnelModes

open Set Filter MeasureTheory
open WP.V5.Stage1.FermiCollar WP.V5.Task2.CriticalMoving
open WP.Geometry.HyperbolicModel Axial Axial.Classification Axial.CyclicCoordinates
open scoped UpperHalfPlane MatrixGroups ENNReal _root_.Topology

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

private theorem axial_periodCell_integral
    (γ : Γ) (hγ : 2 < |Matrix.trace (γ : SL(2,ℝ)).val|)
    (S : Set (ℝ × ℝ)) (hS : MeasurableSet S)
    (hinj : InjOn (OrbitSurface.projection Γ)
      ((axialFermiChart (γ : SL(2,ℝ)) hγ).symm '' S))
    (f : ActualPDE.Surface Γ → ℝ) (hf : Measurable f) :
    let s := translationLength (γ : SL(2,ℝ))
    let e := (axialFermiChart (γ : SL(2,ℝ)) hγ).symm
    (∫ z in OrbitSurface.projection Γ '' (e '' S), f z ∂OrbitSurface.area Γ) =
      ∫ p in S, (s*Real.cosh p.1)*f (OrbitSurface.projection Γ (e p)) := by
  dsimp only
  let s := translationLength (γ : SL(2,ℝ))
  let e := (axialFermiChart (γ : SL(2,ℝ)) hγ).symm
  let X := e '' S
  have hs : 0 < s := translationLength_pos _ hγ
  have hX : MeasurableSet X := e.measurableEmbedding.measurableSet_image.mpr hS
  have hP := OrbitSurface.measurePreserving_projection_area_restrict Γ hX hinj
  have hF : MeasurePreserving e ((physicalFermiArea s).restrict S) (volume.restrict X) := by
    refine ⟨e.continuous.measurable, ?_⟩
    have hm := e.measurableEmbedding.restrict_map (physicalFermiArea s) X
    rw [(axialFermiChart_symm_measurePreserving _ hγ).map_eq,
      show e ⁻¹' X = S from preimage_image_eq _ e.injective] at hm
    exact hm.symm
  let hCom := hP.comp hF
  change (∫ z, f z ∂(OrbitSurface.area Γ).restrict (OrbitSurface.projection Γ '' X)) = _
  rw [← hCom.map_eq, integral_map hCom.measurable.aemeasurable hf.aestronglyMeasurable,
    physicalFermiArea, restrict_withDensity hS]
  have hw (p : ℝ × ℝ) : 0 ≤ s*Real.cosh p.1 := (mul_pos hs (Real.cosh_pos p.1)).le
  simpa only [Function.comp_apply,ENNReal.toReal_ofReal (hw _),smul_eq_mul] using
    integral_withDensity_eq_integral_toReal_smul (μ := volume.restrict S)
      (f := fun p => ENNReal.ofReal (s*Real.cosh p.1)) (by fun_prop)
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)
      (fun p => f (OrbitSurface.projection Γ (e p)))

/-- The actual quotient energy of a C¹ test that vanishes at the outer edge and either
vanishes at the inner edge or starts at the geodesic waist has a quarter lower bound. Both the
mass and energy use the original quotient area and the actual gradient. -/
theorem actual_fermi_band_smooth_rayleigh_lower_of_waist_or_zero_trace
    (γ : Γ) (hγ : 2 < |Matrix.trace (γ : SL(2,ℝ)).val|)
    (a b : ℝ) (hab : a ≤ b)
    (u : ActualPDE.Surface Γ → ℂ)
    (hu : ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift Γ u) UpperHalfPlane.upperHalfPlaneSet)
    (hinj : InjOn (OrbitSurface.projection Γ)
      ((axialFermiChart (γ : SL(2,ℝ)) hγ).symm '' (Ioc a b ×ˢ Ico (0:ℝ) 1))) :
    let e := (axialFermiChart (γ : SL(2,ℝ)) hγ).symm
    let S := OrbitSurface.projection Γ '' (e '' (Ioc a b ×ˢ Ico (0:ℝ) 1))
    (a = 0 ∨ ∀ t ∈ Ico (0:ℝ) 1, u (OrbitSurface.projection Γ (e (a,t))) = 0) →
    (∀ t ∈ Ico (0:ℝ) 1, u (OrbitSurface.projection Γ (e (b,t))) = 0) →
    (1/4:ℝ)*(∫ z in S, ‖u z‖^2 ∂OrbitSurface.area Γ) ≤
      ∫ z in S, complexSurfaceGradientDensity Γ u hu z ∂OrbitSurface.area Γ := by
  dsimp only
  let e := (axialFermiChart (γ : SL(2,ℝ)) hγ).symm
  let s := translationLength (γ : SL(2,ℝ))
  let A := conjugator γ hγ
  let F := complexConjugatedFermiPullback Γ u A s
  let S := Ioc a b ×ˢ Ico (0:ℝ) 1
  let W (r : ℝ) := s*Real.cosh r
  let M (p : ℝ × ℝ) := W p.1 * ‖F p‖^2
  let P (p : ℝ × ℝ) := ((1/4:ℝ)+1/(4*Real.cosh p.1^2))*W p.1*‖F p‖^2
  let E (p : ℝ × ℝ) := W p.1*(‖radialPartial F p‖^2+(W p.1)^(-2:ℤ)*‖angularPartial F p‖^2)
  have hs : 0 < s := translationLength_pos _ hγ
  have hC := contDiff_complexConjugatedFermiPullback Γ u hu A s
  have he (p : ℝ × ℝ) : e p = A • fermiPoint p.1 (s*p.2) := by
    apply (axialFermiChart (γ : SL(2,ℝ)) hγ).injective
    rw [show axialFermiChart (γ : SL(2,ℝ)) hγ (e p) = p from
      (axialFermiChart (γ : SL(2,ℝ)) hγ).apply_symm_apply p, axialFermiChart_frame]
  have hF (p : ℝ × ℝ) : u (OrbitSurface.projection Γ (e p)) = F p := by
    rw [he]
    rfl
  have hDensity (p : ℝ × ℝ) :
      W p.1 * complexSurfaceGradientDensity Γ u hu (OrbitSurface.projection Γ (e p)) = E p := by
    rw [he,← actual_C1_framed_cotangent_density Γ u hu A s hs.ne' p]
    dsimp only [E,W,radialPartial,angularPartial]
    have hp : s * Real.cosh p.1 ≠ 0 := (mul_pos hs (Real.cosh_pos p.1)).ne'
    simp only [zpow_neg]
    grind only [mul_inv_cancel_left₀, mul_pow, zpow_two]
  intro ha hb
  have hAt : a = 0 ∨ ∀ t ∈ Ico (0:ℝ) 1, F (a,t) = 0 :=
    ha.imp id (fun h t ht => (hF (a,t)).symm ▸ h t ht)
  have hBt (t : ℝ) (ht : t ∈ Ico (0:ℝ) 1) : F (b,t) = 0 := (hF (b,t)).symm ▸ hb t ht
  have hDir := physical_fermi_smooth_energy_of_waist_or_zero_trace s a b hs hab F hC hAt hBt
  dsimp only at hDir
  rw [Measure.prod_restrict] at hDir
  change (∫ p in S, P p) ≤ ∫ p in S, E p at hDir
  have hS : MeasurableSet S := measurableSet_Ioc.prod measurableSet_Ico
  have hU : Continuous u := by
    apply (OrbitSurface.continuous_iff Γ u).mpr
    have h := hu.continuousOn.comp_continuous UpperHalfPlane.continuous_coe
      (fun z => z.im_pos)
    simpa only [Function.comp_def, actual_complex_lift_projection] using h
  rw [axial_periodCell_integral Γ γ hγ S hS hinj (fun z => ‖u z‖^2) (hU.norm.pow 2).measurable,
    axial_periodCell_integral Γ γ hγ S hS hinj _ (continuous_complexSurfaceGradientDensity Γ u hu).measurable]
  change (1/4:ℝ)*(∫ p in S, W p.1 * ‖u (OrbitSurface.projection Γ (e p))‖^2) ≤
    ∫ p in S, W p.1 * complexSurfaceGradientDensity Γ u hu (OrbitSurface.projection Γ (e p))
  simp_rw [hF,hDensity]
  change (1/4:ℝ)*(∫ p in S, M p) ≤ ∫ p in S, E p
  rw [← integral_const_mul]
  refine (integral_mono ?_ ?_ (fun p => ?_)).trans hDir
  · have hMc : Continuous M := ((continuous_const.mul Real.continuous_cosh).comp continuous_fst).mul
      (hC.continuous.norm.pow 2)
    exact ((hMc.const_mul (1/4:ℝ)).continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set (Set.prod_mono Ioc_subset_Icc_self Ico_subset_Icc_self)
  · have hW : Continuous (fun p : ℝ × ℝ => W p.1) :=
      (continuous_const.mul Real.continuous_cosh).comp continuous_fst
    have hP : Continuous P := (((continuous_const.add (continuous_const.div
      (continuous_const.mul (Real.continuous_cosh.pow 2))
      (fun r => mul_ne_zero (by norm_num) (pow_ne_zero _ (Real.cosh_pos r).ne')))).comp continuous_fst).mul
        hW).mul (hC.continuous.norm.pow 2)
    exact (hP.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioc_subset_Icc_self Ico_subset_Icc_self)
  · dsimp only [P,M,W]
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)) (sq_nonneg _)

/-- Sharp Dirichlet Rayleigh bound on the original quotient band. -/
theorem actual_fermi_band_smooth_dirichlet_rayleigh_lower
    (γ : Γ) (hγ : 2 < |Matrix.trace (γ : SL(2,ℝ)).val|)
    (a b : ℝ) (hab : a ≤ b)
    (u : ActualPDE.Surface Γ → ℂ)
    (hu : ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift Γ u) UpperHalfPlane.upperHalfPlaneSet)
    (hinj : InjOn (OrbitSurface.projection Γ)
      ((axialFermiChart (γ : SL(2,ℝ)) hγ).symm '' (Ioc a b ×ˢ Ico (0:ℝ) 1))) :
    let e := (axialFermiChart (γ : SL(2,ℝ)) hγ).symm
    let S := OrbitSurface.projection Γ '' (e '' (Ioc a b ×ˢ Ico (0:ℝ) 1))
    (∀ t ∈ Ico (0:ℝ) 1, u (OrbitSurface.projection Γ (e (a,t))) = 0) →
    (∀ t ∈ Ico (0:ℝ) 1, u (OrbitSurface.projection Γ (e (b,t))) = 0) →
    (1/4:ℝ)*(∫ z in S, ‖u z‖^2 ∂OrbitSurface.area Γ) ≤
      ∫ z in S, complexSurfaceGradientDensity Γ u hu z ∂OrbitSurface.area Γ := by
  dsimp only
  intro ha hb
  exact actual_fermi_band_smooth_rayleigh_lower_of_waist_or_zero_trace
    Γ γ hγ a b hab u hu hinj (Or.inr ha) hb

/-- The same bound after removing the artificial outer boundary. Radial
compactness enters only as the support condition for the smooth form core. -/
theorem actual_fermi_end_smooth_rayleigh_lower_of_waist_or_zero_trace
    (γ : Γ) (hγ : 2 < |Matrix.trace (γ : SL(2,ℝ)).val|) (a : ℝ)
    (u : ActualPDE.Surface Γ → ℂ)
    (hu : ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift Γ u) UpperHalfPlane.upperHalfPlaneSet)
    (hinj : InjOn (OrbitSurface.projection Γ)
      ((axialFermiChart (γ : SL(2,ℝ)) hγ).symm '' (Ioi a ×ˢ Ico (0:ℝ) 1))) :
    let e := (axialFermiChart (γ : SL(2,ℝ)) hγ).symm
    let T := OrbitSurface.projection Γ '' (e '' (Ioi a ×ˢ Ico (0:ℝ) 1))
    (a = 0 ∨ ∀ t ∈ Ico (0:ℝ) 1, u (OrbitSurface.projection Γ (e (a,t))) = 0) →
    (∃ R : ℝ, ∀ r > R, ∀ t : ℝ, u (OrbitSurface.projection Γ (e (r,t))) = 0) →
    (1/4:ℝ)*(∫ z in T, ‖u z‖^2 ∂OrbitSurface.area Γ) ≤
      ∫ z in T, complexSurfaceGradientDensity Γ u hu z ∂OrbitSurface.area Γ := by
  dsimp only
  intro ha hTail
  obtain ⟨R,hR⟩ := hTail
  let b := max a R + 1
  let e := (axialFermiChart (γ : SL(2,ℝ)) hγ).symm
  let s := translationLength (γ : SL(2,ℝ))
  let A := conjugator γ hγ
  let F := complexConjugatedFermiPullback Γ u A s
  let S := Ioc a b ×ˢ Ico (0:ℝ) 1
  let T := Ioi a ×ˢ Ico (0:ℝ) 1
  let W (r : ℝ) := s*Real.cosh r
  have hab : a ≤ b := (le_max_left a R).trans (le_add_of_nonneg_right zero_le_one)
  have hRb : R < b := (le_max_right a R).trans_lt (lt_add_of_pos_right _ zero_lt_one)
  have hST : S ⊆ T := Set.prod_mono (fun _ h => h.1) Subset.rfl
  have hS : MeasurableSet S := measurableSet_Ioc.prod measurableSet_Ico
  have hT : MeasurableSet T := measurableSet_Ioi.prod measurableSet_Ico
  have hSinj : InjOn (OrbitSurface.projection Γ) (e '' S) := hinj.mono (image_mono hST)
  have hBand := actual_fermi_band_smooth_rayleigh_lower_of_waist_or_zero_trace
    Γ γ hγ a b hab u hu hSinj ha (fun t _ => hR b hRb t)
  have hU : Continuous u := by
    apply (OrbitSurface.continuous_iff Γ u).mpr
    have h := hu.continuousOn.comp_continuous UpperHalfPlane.continuous_coe
      (fun z => z.im_pos)
    simpa only [Function.comp_def, actual_complex_lift_projection] using h
  have he (p : ℝ × ℝ) : e p = A • fermiPoint p.1 (s*p.2) := by
    apply (axialFermiChart (γ : SL(2,ℝ)) hγ).injective
    rw [show axialFermiChart (γ : SL(2,ℝ)) hγ (e p) = p from
      (axialFermiChart (γ : SL(2,ℝ)) hγ).apply_symm_apply p, axialFermiChart_frame]
  have hFzero (p : ℝ × ℝ) (hp : R < p.1) : F p = 0 := by
    rw [← show u (OrbitSurface.projection Γ (e p)) = F p from by rw [he]; rfl]
    exact hR p.1 hp p.2
  have hGzero (p : ℝ × ℝ) (hp : R < p.1) :
      W p.1 * complexSurfaceGradientDensity Γ u hu (OrbitSurface.projection Γ (e p)) = 0 := by
    have hNear : F =ᶠ[𝓝 p] (fun _ => 0) := by
      filter_upwards [isOpen_lt continuous_const continuous_fst |>.mem_nhds hp] with q hq
      exact hFzero q hq
    have hd : fderiv ℝ F p = 0 := by
      rw [hNear.fderiv_eq]
      simp [fderiv_fun_const]
    rw [he, ← actual_C1_framed_cotangent_density Γ u hu A s
      (translationLength_pos _ hγ).ne' p]
    change W p.1 * ‖fderiv ℝ F p (1,0)‖^2 + (W p.1)⁻¹ * ‖fderiv ℝ F p (0,1)‖^2 = 0
    simp [hd]
  have hBandEnd (f : ℝ × ℝ → ℝ) (hf : ∀ p : ℝ × ℝ, R < p.1 → f p = 0) :
      (∫ p in S, f p) = ∫ p in T, f p := by
    have h0 : ∀ᵐ p ∂((volume : Measure (ℝ × ℝ)).restrict T), p ∉ S → f p = 0 := by
      filter_upwards [ae_restrict_mem hT] with p hp hps
      have hbp : b < p.1 := lt_of_not_ge (fun hn => hps ⟨⟨hp.1,hn⟩,hp.2⟩)
      exact hf p (hRb.trans hbp)
    simpa only [Measure.restrict_restrict hS, inter_eq_left.mpr hST] using
      setIntegral_eq_integral_of_ae_compl_eq_zero h0
  let H₁ (p : ℝ × ℝ) := W p.1 * ‖u (OrbitSurface.projection Γ (e p))‖^2
  let H₂ (p : ℝ × ℝ) := W p.1 * complexSurfaceGradientDensity Γ u hu (OrbitSurface.projection Γ (e p))
  have hH₁ (p : ℝ × ℝ) (hp : R < p.1) : H₁ p = 0 := by
    dsimp only [H₁]
    rw [hR _ hp _, norm_zero, zero_pow (by norm_num), mul_zero]
  have hM := axial_periodCell_integral Γ γ hγ T hT hinj (fun z => ‖u z‖^2) (hU.norm.pow 2).measurable
  have hE := axial_periodCell_integral Γ γ hγ T hT hinj _
    (continuous_complexSurfaceGradientDensity Γ u hu).measurable
  dsimp only at hM hE
  change (∫ _ in _, _ ∂_) = ∫ p in T, H₁ p at hM
  change (∫ _ in _, _ ∂_) = ∫ p in T, H₂ p at hE
  rw [hM,hE,← hBandEnd H₁ hH₁,← hBandEnd H₂ hGzero]
  rw [axial_periodCell_integral Γ γ hγ S hS hSinj (fun z => ‖u z‖^2) (hU.norm.pow 2).measurable,
    axial_periodCell_integral Γ γ hγ S hS hSinj _ (continuous_complexSurfaceGradientDensity Γ u hu).measurable] at hBand
  exact hBand

/-- Sharp Dirichlet Rayleigh bound on the original quotient end. -/
theorem actual_fermi_end_smooth_dirichlet_rayleigh_lower
    (γ : Γ) (hγ : 2 < |Matrix.trace (γ : SL(2,ℝ)).val|) (a : ℝ)
    (u : ActualPDE.Surface Γ → ℂ)
    (hu : ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift Γ u) UpperHalfPlane.upperHalfPlaneSet)
    (hinj : InjOn (OrbitSurface.projection Γ)
      ((axialFermiChart (γ : SL(2,ℝ)) hγ).symm '' (Ioi a ×ˢ Ico (0:ℝ) 1))) :
    let e := (axialFermiChart (γ : SL(2,ℝ)) hγ).symm
    let T := OrbitSurface.projection Γ '' (e '' (Ioi a ×ˢ Ico (0:ℝ) 1))
    (∀ t ∈ Ico (0:ℝ) 1, u (OrbitSurface.projection Γ (e (a,t))) = 0) →
    (∃ R : ℝ, ∀ r > R, ∀ t : ℝ, u (OrbitSurface.projection Γ (e (r,t))) = 0) →
    (1/4:ℝ)*(∫ z in T, ‖u z‖^2 ∂OrbitSurface.area Γ) ≤
      ∫ z in T, complexSurfaceGradientDensity Γ u hu z ∂OrbitSurface.area Γ := by
  dsimp only
  intro ha hTail
  exact actual_fermi_end_smooth_rayleigh_lower_of_waist_or_zero_trace
    Γ γ hγ a u hu hinj (Or.inr ha) hTail

/-- Sharp Rayleigh bound on the original physical outward funnel with arbitrary
trace at its geodesic waist, for tests with radially bounded support. -/
theorem actual_fermi_outward_smooth_rayleigh_lower
    (γ : Γ) (hγ : 2 < |Matrix.trace (γ : SL(2,ℝ)).val|)
    (u : ActualPDE.Surface Γ → ℂ)
    (hu : ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift Γ u) UpperHalfPlane.upperHalfPlaneSet)
    (hinj : InjOn (OrbitSurface.projection Γ)
      ((axialFermiChart (γ : SL(2,ℝ)) hγ).symm '' (Ioi (0 : ℝ) ×ˢ Ico (0:ℝ) 1))) :
    let e := (axialFermiChart (γ : SL(2,ℝ)) hγ).symm
    let T := OrbitSurface.projection Γ '' (e '' (Ioi (0 : ℝ) ×ˢ Ico (0:ℝ) 1))
    (∃ R : ℝ, ∀ r > R, ∀ t : ℝ, u (OrbitSurface.projection Γ (e (r,t))) = 0) →
    (1/4:ℝ)*(∫ z in T, ‖u z‖^2 ∂OrbitSurface.area Γ) ≤
      ∫ z in T, complexSurfaceGradientDensity Γ u hu z ∂OrbitSurface.area Γ := by
  dsimp only
  intro hTail
  exact actual_fermi_end_smooth_rayleigh_lower_of_waist_or_zero_trace
    Γ γ hγ 0 u hu hinj (Or.inl rfl) hTail

end WP.V5.Spectral.FunnelModes
