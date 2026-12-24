import Papers.WP.Proof.Spectral.Funnel.Energy.ActualFunnelDirichletForm
import Papers.WP.Proof.Spectral.Funnel.Energy.FunnelExteriorDistance
import Papers.WP.Proof.Spectral.CriticalMatching.CuspFourier.DenseCuspDirichlet

/-! The homogeneous Dirichlet Rayleigh bound for the original exterior.
The zero extension uses the existing actual surface weak form domain. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0

namespace WP.V5.Spectral.FunnelModes

open Set Filter MeasureTheory
open WP.V5.Stage1.FermiCollar WP.V5.Stage1.FermiCollar.ClassicalTargets
open WP.V5.Task2.CriticalMoving WP.V5.Stage1.DenseCuspZero
open WP.Geometry.HyperbolicModel Axial Axial.Classification Axial.CyclicCoordinates
open WP.Geometry.HyperbolicModel.ConvexDomain
open scoped UpperHalfPlane MatrixGroups ENNReal _root_.Topology

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

theorem actual_smooth_weakEnergy_eq_quotient_density
    (u : ActualPDE.Surface Γ → ℂ) (hu : ActualPDE.IsSmoothSquareIntegrable Γ u) :
    let h := hu.1.of_le (by simp : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))
    weakEnergy Γ u =
      ∫⁻ x, ENNReal.ofReal (complexSurfaceGradientDensity Γ u h x) ∂OrbitSurface.area Γ := by
  dsimp only
  let h : ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift Γ u) UpperHalfPlane.upperHalfPlaneSet :=
    hu.1.of_le (by simp)
  have hm : Measurable (fun x => ENNReal.ofReal (complexSurfaceGradientDensity Γ u h x)) :=
    (continuous_complexSurfaceGradientDensity Γ u h).measurable.ennreal_ofReal
  rw [actual_smooth_weakEnergy_eq_gradient Γ u hu, gradientEnergy,
    OrbitSurface.area_eq_map_restrict Γ (OrbitSurface.isFundamentalDomain Γ),
    lintegral_map hm (OrbitSurface.measurable_projection Γ)]
  apply lintegral_congr
  intro z
  rw [complexSurfaceGradientDensity_projection Γ u h z]
  have heq : planeLift Γ u = ActualPDE.zeroExtendedLift Γ u ∘ Complex.equivRealProdCLM.symm := rfl
  have hAt := ((h.differentiableOn (by norm_num)).differentiableAt
    (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds z.im_pos)).hasFDerivAt
  have hb : Complex.equivRealProdCLM.symm (z.re,z.im) = (z : ℂ) := by
    apply Complex.ext <;> simp [Complex.equivRealProdCLM_symm_apply]
  have hD := (hb ▸ hAt).comp (z.re,z.im) (Complex.equivRealProdCLM.symm.hasFDerivAt)
  have hD₁ : Complex.equivRealProdCLM.symm (1,0) = (1:ℂ) := by
    apply Complex.ext <;> simp [Complex.equivRealProdCLM_symm_apply]
  have hD₂ : Complex.equivRealProdCLM.symm (0,1) = Complex.I := by
    apply Complex.ext <;> simp [Complex.equivRealProdCLM_symm_apply]
  rw [heq,hD.fderiv]
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,hD₁,hD₂,hb]

/-- Compactly supported smooth Dirichlet tests on the actual exterior
satisfy the quarter weak form lower bound on the complete original surface. -/
theorem actual_funnel_smooth_weakEnergy_lower
    (C : Set ℍ) (hc : IsClosed C) (hconv : GeodesicallyConvex C)
    (hgeo : LocallyGeodesicBoundary C) (hInv : Invariant Γ C) (o : ℍ) (ho : o ∈ interior C)
    (γ : Γ) (hγ : 2 < |Matrix.trace (γ : SL(2,ℝ)).val|)
    (hAxis : range (conjugateAxis (conjugator γ hγ)) ⊆ frontier C)
    (hSide : ((conjugator γ hγ)⁻¹ • o).re < 0)
    (hBoundary : OrbitSurface.projection Γ '' range (conjugateAxis (conjugator γ hγ)) =
      OrbitSurface.projection Γ '' frontier C)
    (hinj : InjOn (OrbitSurface.projection Γ)
      ((axialFermiChart (γ : SL(2,ℝ)) hγ).symm '' (Ioi (0:ℝ) ×ˢ Ico (0:ℝ) 1)))
    (u : ActualPDE.Surface Γ → ℂ) (hu : ActualPDE.IsSmoothSquareIntegrable Γ u)
    (huCompact : HasCompactSupport u) (huSupport : tsupport u ⊆ (imageDomain Γ C)ᶜ)
    (huEnergy : weakEnergy Γ u < ⊤) :
    (1/4:ℝ≥0∞)*squareMass u univ ≤ weakEnergy Γ u := by
  let E := axialFermiChart (γ : SL(2,ℝ)) hγ
  let π := OrbitSurface.projection Γ
  let S := π '' (E.symm '' (Ioi (0:ℝ) ×ˢ Ico (0:ℝ) 1))
  let A := conjugator γ hγ
  let s := translationLength (γ : SL(2,ℝ))
  let h : ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift Γ u) UpperHalfPlane.upperHalfPlaneSet :=
    hu.1.of_le (by simp)
  let G := complexSurfaceGradientDensity Γ u h
  let M := fun x : ActualPDE.Surface Γ => ‖u x‖^2
  have hCover : (imageDomain Γ C)ᶜ ⊆ S :=
    exterior_fermi_periodCell_covers_core_complement Γ C hc hconv hgeo hInv o ho γ hγ hAxis hSide hBoundary
  have hWaist (t : ℝ) (_ : t ∈ Ico (0:ℝ) 1) : u (π (E.symm (0,t))) = 0 := by
    have he : E.symm (0,t) = A • fermiPoint 0 (s*t) := by
      apply E.injective
      rw [E.apply_symm_apply]
      exact (axialFermiChart_frame (γ : SL(2,ℝ)) hγ (0,t)).symm
    have hpoint : fermiPoint 0 (s*t) = Axial.axis (s*t) := by
      apply UpperHalfPlane.ext
      apply Complex.ext <;> simp [fermiPoint,Axial.axis]
    have ha : E.symm (0,t) ∈ C := by
      rw [he,hpoint]
      exact hc.frontier_subset (hAxis ⟨s*t,rfl⟩)
    apply image_eq_zero_of_notMem_tsupport
    intro hmem
    exact huSupport hmem ⟨E.symm (0,t),ha,rfl⟩
  have hRadial : ∃ R : ℝ, ∀ r > R, ∀ t : ℝ, u (π (E.symm (r,t))) = 0 := by
    obtain ⟨R,hR,hBound⟩ := compact_outward_fermi_radial_bounded Γ C hconv hInv o ho γ hγ hAxis hSide
      (tsupport u) huCompact
    refine ⟨R,fun r hr t => ?_⟩
    apply image_eq_zero_of_notMem_tsupport
    intro hz
    have hpos : 0 < (E (E.symm (r,t))).1 := by
      rw [E.apply_symm_apply]
      exact hR.trans_lt hr
    have hb : (E (E.symm (r,t))).1 ≤ R := hBound (E.symm (r,t)) hz hpos
    rw [E.apply_symm_apply] at hb
    exact hr.not_ge hb
  have hLower : (1/4:ℝ)*(∫ x in S, M x ∂OrbitSurface.area Γ) ≤
      ∫ x in S, G x ∂OrbitSurface.area Γ :=
    actual_fermi_end_smooth_dirichlet_rayleigh_lower Γ γ hγ 0 u h hinj hWaist hRadial
  have hG0 (x : ActualPDE.Surface Γ) : 0 ≤ G x := by
    obtain ⟨z,rfl⟩ := OrbitSurface.projection_surjective Γ x
    rw [show G (π z) = _ from complexSurfaceGradientDensity_projection Γ u h z]
    positivity
  have hID : weakEnergy Γ u = ∫⁻ x, ENNReal.ofReal (G x) ∂OrbitSurface.area Γ :=
    actual_smooth_weakEnergy_eq_quotient_density Γ u hu
  have hGint : Integrable G (OrbitSurface.area Γ) := by
    apply (lintegral_ofReal_ne_top_iff_integrable
      (continuous_complexSurfaceGradientDensity Γ u h).aestronglyMeasurable
      (Eventually.of_forall hG0)).mp
    exact hID ▸ huEnergy.ne
  have hMint : Integrable M (OrbitSurface.area Γ) :=
    (memLp_two_iff_integrable_sq_norm hu.2.aestronglyMeasurable).mp hu.2
  have hM0 : ∀ᵐ x ∂(OrbitSurface.area Γ), x ∉ S → M x = 0 := by
    filter_upwards with x hx
    have hu0 : u x = 0 := image_eq_zero_of_notMem_tsupport (fun hm => hx (hCover (huSupport hm)))
    simp [M,hu0]
  rw [hID,squareMass,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hMint (Eventually.of_forall fun x => sq_nonneg ‖u x‖),
    ← ofReal_integral_eq_lintegral_ofReal hGint (Eventually.of_forall hG0),
    ← setIntegral_eq_integral_of_ae_compl_eq_zero hM0]
  have hGle : (∫ x in S, G x ∂OrbitSurface.area Γ) ≤ ∫ x, G x ∂OrbitSurface.area Γ :=
    integral_mono_measure Measure.restrict_le_self (Eventually.of_forall hG0) hGint
  have hQuarter : (1/4:ℝ≥0∞) = ENNReal.ofReal (1/4:ℝ) := by
    apply (ENNReal.toReal_eq_toReal_iff' (by norm_num) ENNReal.ofReal_ne_top).mp
    rw [ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_div]
    norm_num
  rw [hQuarter, ← ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤1/4)]
  exact ENNReal.ofReal_le_ofReal (hLower.trans hGle)

private theorem squareMass_univ_eq_L2 (u : ActualPDE.Surface Γ → ℂ)
    (hu : MemLp u 2 (ActualPDE.surfaceArea Γ)) :
    squareMass u univ = ENNReal.ofReal (‖hu.toLp u‖^2) := by
  rw [squareMass,Measure.restrict_univ]
  exact WP.Spectral.RelativeGeodesic.l2_square_mass_eq (ActualPDE.surfaceArea Γ) hu

section Exterior

variable (C : Set ℍ) (hc : IsClosed C) (hconv : GeodesicallyConvex C)
  (hgeo : LocallyGeodesicBoundary C) (hInv : Invariant Γ C) (o : ℍ) (ho : o ∈ interior C)
  (γ : Γ) (hγ : 2 < |Matrix.trace (γ : SL(2,ℝ)).val|)
  (hAxis : range (conjugateAxis (conjugator γ hγ)) ⊆ frontier C)
  (hSide : ((conjugator γ hγ)⁻¹ • o).re < 0)
  (hBoundary : OrbitSurface.projection Γ '' range (conjugateAxis (conjugator γ hγ)) =
    OrbitSurface.projection Γ '' frontier C)
  (hinj : InjOn (OrbitSurface.projection Γ)
    ((axialFermiChart (γ : SL(2,ℝ)) hγ).symm '' (Ioi (0:ℝ) ×ˢ Ico (0:ℝ) 1)))

include hc hconv hgeo hInv ho hAxis hSide hBoundary hinj

/-- The original homogeneous weak Dirichlet form on the full exterior has
its quarter lower bound. The weak energy enters by its actual gradients on
the fundamental domain, and the closed form domain is the original smooth
zero-extension closure. -/
theorem actual_funnel_weak_dirichlet_energy_lower (u : ActualPDE.Surface Γ → ℂ)
    (hu : HasCoreDirichletForm (imageDomain Γ C)ᶜ u) :
    (1/4:ℝ≥0∞) * squareMass u univ ≤ weakEnergy Γ u := by
  refine coreDirichlet_energy_lower_of_smooth (imageDomain Γ C)ᶜ (1/4) u hu ?_
  intro f hf hc' hs he
  exact actual_funnel_smooth_weakEnergy_lower Γ C hc hconv hgeo hInv o ho γ hγ hAxis hSide hBoundary hinj
    f hf hc' (hs.trans interior_subset) he

/-- The variational Dirichlet bottom of the original geometric funnel is
bounded below by one quarter on all weak zero-extension tests. -/
theorem actual_funnel_coreDirichletBottom_lower :
    (1/4:ℝ≥0∞) ≤ coreDirichletBottom (Γ := Γ) (imageDomain Γ C)ᶜ := by
  refine le_iInf fun u => le_iInf fun hu => le_iInf fun hu0 => le_iInf fun hD => ?_
  have hMass := squareMass_univ_eq_L2 Γ u hu
  have hMne : squareMass u univ ≠ 0 := by
    rw [hMass]
    exact (ENNReal.ofReal_pos.mpr (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hu0))).ne'
  have hMtop : squareMass u univ ≠ ⊤ := hMass.symm ▸ ENNReal.ofReal_ne_top
  exact (ENNReal.le_div_iff_mul_le (Or.inl hMne) (Or.inl hMtop)).2
    (actual_funnel_weak_dirichlet_energy_lower Γ C hc hconv hgeo hInv o ho γ hγ hAxis hSide hBoundary hinj u hD)

end Exterior

end WP.V5.Spectral.FunnelModes
