import Papers.WP.Proof.Geometry.ActualSurfaceDirichlet.MoebiusGradient
import Papers.WP.Proof.Spectral.ActualQuotientPDE

/-! A genuine gradient-energy function on the existing actual orbit surface,
obtained by proving deck invariance of the same C1 quotient pullback. Its local
integral is identified using the original area on every injective Borel piece.
No spectral, trace or energy-comparison field is introduced. -/

noncomputable section

open MeasureTheory Set
open scoped UpperHalfPlane MatrixGroups Topology

namespace WP.V5.Stage1.FermiCollar

open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving

variable (Γ : Subgroup SL(2, ℝ))

def realComplexLift (u : ActualPDE.Surface Γ → ℝ) (z : ℂ) : ℝ :=
  (ActualPDE.zeroExtendedLift Γ (fun x => (u x : ℂ)) z).re

theorem realComplexLift_projection (u : ActualPDE.Surface Γ → ℝ) (z : ℍ) :
    realComplexLift Γ u (z : ℂ) = u (OrbitSurface.projection Γ z) := by
  unfold realComplexLift ActualPDE.zeroExtendedLift
  have hz : 0 < (z : ℂ).im := z.im_pos
  rw [dite_eq_left hz]
  rfl

theorem realComplexLift_deck_neighborhood (u : ActualPDE.Surface Γ → ℝ)
    (gamma : Γ) (z : ℍ) :
    (realComplexLift Γ u ∘
      moebiusComplex (Matrix.SpecialLinearGroup.mapGL ℝ (gamma : SL(2, ℝ)))) =ᶠ[𝓝 (z : ℂ)]
      realComplexLift Γ u := by
  have hup : ∀ᶠ w : ℂ in 𝓝 (z : ℂ), 0 < w.im :=
    UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds z.im_pos
  filter_upwards [hup] with w hw
  let v : ℍ := ⟨w, hw⟩
  change realComplexLift Γ u
    ((Matrix.SpecialLinearGroup.mapGL ℝ (gamma : SL(2, ℝ)) •
      UpperHalfPlane.ofComplex w : ℍ) : ℂ) = _
  rw [UpperHalfPlane.ofComplex_apply_of_im_pos hw]
  change realComplexLift Γ u ((gamma • v : ℍ) : ℂ) = realComplexLift Γ u (v : ℂ)
  rw [realComplexLift_projection, realComplexLift_projection, OrbitSurface.projection_smul]

theorem actual_gradient_deck_invariant (u : ActualPDE.Surface Γ → ℝ)
    (hu : ContDiffOn ℝ 1 (realComplexLift Γ u) UpperHalfPlane.upperHalfPlaneSet)
    (gamma : Γ) (z : ℍ) :
    complexGradientDensity (realComplexLift Γ u) (gamma • z) =
      complexGradientDensity (realComplexLift Γ u) z := by
  let g := Matrix.SpecialLinearGroup.mapGL ℝ (gamma : SL(2, ℝ))
  have hg : 0 < g.val.det := by simp [g]
  have hf : DifferentiableAt ℝ (realComplexLift Γ u) ((g • z : ℍ) : ℂ) :=
    (hu.differentiableOn (by norm_num)).differentiableAt
      (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds (g • z).im_pos)
  have h := complexGradientDensity_moebius g hg z (realComplexLift Γ u) hf
  have hd := (realComplexLift_deck_neighborhood Γ u gamma z).fderiv_eq (𝕜 := ℝ)
  unfold complexGradientDensity at h
  rw [hd] at h
  exact h.symm

def surfaceGradientDensity (u : ActualPDE.Surface Γ → ℝ)
    (hu : ContDiffOn ℝ 1 (realComplexLift Γ u) UpperHalfPlane.upperHalfPlaneSet) :
    ActualPDE.Surface Γ → ℝ :=
  Quotient.lift (complexGradientDensity (realComplexLift Γ u)) (by
    intro z w hzw
    obtain ⟨gamma, hgamma⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp hzw)
    rw [← hgamma]
    exact actual_gradient_deck_invariant Γ u hu gamma w)

theorem surfaceGradientDensity_projection (u : ActualPDE.Surface Γ → ℝ)
    (hu : ContDiffOn ℝ 1 (realComplexLift Γ u) UpperHalfPlane.upperHalfPlaneSet) (z : ℍ) :
    surfaceGradientDensity Γ u hu (OrbitSurface.projection Γ z) =
      complexGradientDensity (realComplexLift Γ u) z := rfl

theorem continuous_complexGradientDensity {f : ℂ → ℝ}
    (hf : ContDiffOn ℝ 1 f UpperHalfPlane.upperHalfPlaneSet) :
    Continuous (complexGradientDensity f) := by
  have hc : Continuous (fun z : ℍ => fderiv ℝ f (z : ℂ)) :=
    (hf.continuousOn_fderiv_of_isOpen UpperHalfPlane.isOpen_upperHalfPlaneSet
      le_rfl).comp_continuous
      UpperHalfPlane.continuous_coe (fun z => z.im_pos)
  exact (UpperHalfPlane.continuous_im.pow 2).mul
    (((hc.clm_apply continuous_const).pow 2).add ((hc.clm_apply continuous_const).pow 2))

theorem continuous_surfaceGradientDensity (u : ActualPDE.Surface Γ → ℝ)
    (hu : ContDiffOn ℝ 1 (realComplexLift Γ u) UpperHalfPlane.upperHalfPlaneSet) :
    Continuous (surfaceGradientDensity Γ u hu) := by
  apply (OrbitSurface.continuous_iff Γ _).mpr
  exact continuous_complexGradientDensity hu

/-- The same genuine energy on an injective physical piece, using actual area. -/
theorem actual_injective_piece_energy_integral [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (u : ActualPDE.Surface Γ → ℝ)
    (hu : ContDiffOn ℝ 1 (realComplexLift Γ u) UpperHalfPlane.upperHalfPlaneSet)
    {s : Set ℍ} (hs : MeasurableSet s) (hinj : InjOn (OrbitSurface.projection Γ) s) :
    (∫ p in OrbitSurface.projection Γ '' s, surfaceGradientDensity Γ u hu p
      ∂OrbitSurface.area Γ) =
      ∫ z in s, complexGradientDensity (realComplexLift Γ u) z := by
  have hm := OrbitSurface.measurePreserving_projection_area_restrict Γ hs hinj
  rw [← hm.map_eq, integral_map hm.measurable.aemeasurable
    (continuous_surfaceGradientDensity Γ u hu).aestronglyMeasurable]
  rfl

end WP.V5.Stage1.FermiCollar
