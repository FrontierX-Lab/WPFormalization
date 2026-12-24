import Papers.WP.Proof.Geometry.ActualComplexCollarEnergy.ComplexCollarEnergy
import Papers.WP.Proof.Spectral.ActualCuspSubquarter.CutoffProduct
import Papers.WP.Proof.Spectral.Classical.ActualNodalComponentCutoff

/-! Gradient control for a localized real nodal cutoff. -/

noncomputable section

open Filter MeasureTheory Set Topology
open scoped UpperHalfPlane MatrixGroups ContDiff

namespace WP.V5.Spectral.Classical

open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving WP.V5.Stage1.FermiCollar

attribute [local instance] Classical.propDecidable

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- The weighted gradient bound for a scalar cutoff supported in an open region. -/
theorem actual_open_region_cutoff_weighted_gradient_le
    (u : ActualPDE.Surface Γ → ℂ)
    (hu : ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift Γ u) UpperHalfPlane.upperHalfPlaneSet)
    (huReal : ∀ p, (u p).im = 0)
    (χ : ActualPDE.Surface Γ → ℝ)
    (hχ : ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift Γ fun p => (χ p : ℂ))
      UpperHalfPlane.upperHalfPlaneSet)
    (hχB : ∀ p, 0 ≤ χ p ∧ χ p ≤ 1)
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ 1 ψ) (hψB : ∀ t, 0 ≤ ψ t ∧ ψ t ≤ 1)
    (D : Set (ActualPDE.Surface Γ)) (hD : IsOpen D) :
    let η (p : ActualPDE.Surface Γ) : ℂ := if p ∈ D then ((χ p * ψ (u p).re : ℝ) : ℂ) else 0
    ∀ (hη : ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift Γ η) UpperHalfPlane.upperHalfPlaneSet),
      tsupport η ⊆ D →
      ∀ p,
        ‖u p‖ ^ 2 * complexSurfaceGradientDensity Γ η hη p ≤
          2 * ‖u p‖ ^ 2 * complexSurfaceGradientDensity Γ (fun q => (χ q : ℂ)) hχ p +
          2 * |(u p).re * deriv ψ (u p).re| ^ 2 * complexSurfaceGradientDensity Γ u hu p := by
  intro η hη hSupp p
  obtain ⟨z,rfl⟩ := OrbitSurface.projection_surjective Γ p
  let p := OrbitSurface.projection Γ z
  change ‖u p‖ ^ 2 * complexSurfaceGradientDensity Γ η hη p ≤ _
  have hHP := UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds z.im_pos
  by_cases hp : p ∈ D
  · let F := ActualPDE.zeroExtendedLift Γ (fun q => (χ q : ℂ))
    let G := ActualPDE.zeroExtendedLift Γ u
    let P : ℂ → ℂ := fun y => (ψ (G y).re : ℂ)
    have hF : DifferentiableAt ℝ F (z : ℂ) := (hχ.differentiableOn (by simp)).differentiableAt hHP
    have hG : DifferentiableAt ℝ G (z : ℂ) := (hu.differentiableOn (by simp)).differentiableAt hHP
    have hGz : G (z : ℂ) = u p := dite_eq_left z.im_pos
    have hFz : F (z : ℂ) = (χ p : ℂ) := dite_eq_left z.im_pos
    have hPre : HasFDerivAt (fun y => (G y).re)
        (Complex.reCLM.comp (fderiv ℝ G (z : ℂ))) (z : ℂ) :=
      Complex.reCLM.hasFDerivAt.comp (z : ℂ) hG.hasFDerivAt
    have hDer : HasDerivAt ψ (deriv ψ ((G (z : ℂ)).re)) ((G (z : ℂ)).re) :=
      ((hψ.differentiable (by simp)).differentiableAt).hasDerivAt
    have hP := Complex.ofRealCLM.hasFDerivAt.comp (z : ℂ)
      (hDer.hasFDerivAt.comp (z : ℂ) hPre)
    have hP' : HasFDerivAt P _ (z : ℂ) := hP
    have hPdiff : DifferentiableAt ℝ P (z : ℂ) := hP'.differentiableAt
    have hPnorm (a : ℂ) : ‖fderiv ℝ P (z : ℂ) a‖ ≤
        |deriv ψ (u p).re| * ‖fderiv ℝ G (z : ℂ) a‖ := by
      have he : fderiv ℝ P (z : ℂ) a =
          ((deriv ψ (u p).re * (fderiv ℝ G (z : ℂ) a).re : ℝ) : ℂ) := by
        rw [← hGz, hP'.fderiv]
        simp [ContinuousLinearMap.comp_apply, mul_comm]
      rw [he, Complex.norm_real, Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (abs_nonneg _)
    have hW := UpperHalfPlane.isOpenEmbedding_coe.isOpenMap _
      (hD.preimage (OrbitSurface.continuous_projection Γ))
    have hLocal : ActualPDE.zeroExtendedLift Γ η =ᶠ[𝓝 (z : ℂ)] (F * P) := by
      filter_upwards [hW.mem_nhds (mem_image_of_mem UpperHalfPlane.coe hp)] with y hy
      obtain ⟨a, ha, rfl⟩ := hy
      have haD : OrbitSurface.projection Γ a ∈ D := ha
      simp [η, F, G, P, ActualPDE.zeroExtendedLift, a.im_pos, haD]
    have hFnorm : ‖F (z : ℂ)‖ ≤ 1 := by
      rw [hFz, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hχB p).1]
      exact (hχB p).2
    have hPvalue : ‖P (z : ℂ)‖ ≤ 1 := by
      change ‖(ψ ((G (z : ℂ)).re) : ℂ)‖ ≤ 1
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hψB _).1]
      exact (hψB _).2
    have hWhich : u p = (((u p).re : ℝ) : ℂ) :=
      Complex.ext (Complex.ofReal_re _).symm ((huReal p).trans (Complex.ofReal_im _).symm)
    have hImaginary : ‖u p‖ = |(u p).re| := by
      conv_lhs => rw [hWhich]
      rw [Complex.norm_real, Real.norm_eq_abs]
    let d := |deriv ψ (u p).re|
    have hDirectional (a : ℂ) :
        ‖u p‖ ^ 2 * ‖fderiv ℝ (F * P) (z : ℂ) a‖ ^ 2 ≤
          2 * ‖u p‖ ^ 2 * ‖fderiv ℝ F (z : ℂ) a‖ ^ 2 +
            2 * |(u p).re * deriv ψ (u p).re| ^ 2 * ‖fderiv ℝ G (z : ℂ) a‖ ^ 2 := by
      let A := ‖fderiv ℝ F (z : ℂ) a‖
      let B := ‖fderiv ℝ G (z : ℂ) a‖
      have hTri : ‖fderiv ℝ (F * P) (z : ℂ) a‖ ≤ A + d * B := by
        rw [fderiv_mul hF hPdiff]
        change ‖F (z : ℂ) • fderiv ℝ P (z : ℂ) a + P (z : ℂ) • fderiv ℝ F (z : ℂ) a‖ ≤ _
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, add_comm]
        refine add_le_add ?_ ?_
        · simpa only [one_mul] using mul_le_mul_of_nonneg_right hPvalue (norm_nonneg _)
        · calc
            ‖F (z : ℂ)‖ * ‖fderiv ℝ P (z : ℂ) a‖ ≤ ‖fderiv ℝ P (z : ℂ) a‖ :=
              mul_le_of_le_one_left (norm_nonneg _) hFnorm
            _ ≤ d * B := hPnorm a
      have hSquare := pow_le_pow_left₀ (norm_nonneg _) hTri 2
      have hBase : (A + d * B) ^ 2 ≤ 2 * A ^ 2 + 2 * (d * B) ^ 2 := by
        nlinarith only [sq_nonneg (A - d * B)]
      have h := mul_le_mul_of_nonneg_left (hSquare.trans hBase) (sq_nonneg ‖u p‖)
      change ‖u p‖ ^ 2 * ‖fderiv ℝ (F * P) (z : ℂ) a‖ ^ 2 ≤
        2 * ‖u p‖ ^ 2 * A ^ 2 + 2 * |(u p).re * deriv ψ (u p).re| ^ 2 * B ^ 2
      refine h.trans_eq ?_
      rw [abs_mul, ← hImaginary]
      change _ = 2 * ‖u p‖ ^ 2 * A ^ 2 + 2 * (‖u p‖ * d) ^ 2 * B ^ 2
      ring
    rw [complexSurfaceGradientDensity_projection, complexSurfaceGradientDensity_projection,
      complexSurfaceGradientDensity_projection, hLocal.fderiv_eq]
    refine (le_of_eq ?_).trans
      ((mul_le_mul_of_nonneg_left (add_le_add (hDirectional 1) (hDirectional Complex.I))
        (sq_nonneg z.im)).trans_eq ?_)
    · ring
    · ring
  · have hz := ActualOperator.complexSurfaceGradientDensity_eq_zero_of_notMem_tsupport Γ η hη p
      (fun h => hp (hSupp h))
    rw [hz,mul_zero]
    rw [complexSurfaceGradientDensity_projection, complexSurfaceGradientDensity_projection]
    positivity

/-- For one positive nodal region, the weighted cutoff-gradient energy is
controlled by the exterior cutoff gradient and the derivative of the
scalar truncation at the actual section value. -/
theorem actual_nodal_cutoff_weighted_gradient_le
    (u : ActualPDE.Surface Γ → ℂ)
    (hu : ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift Γ u) UpperHalfPlane.upperHalfPlaneSet)
    (huReal : ∀ p, (u p).im = 0)
    (χ : ActualPDE.Surface Γ → ℝ)
    (hχ : ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift Γ fun p => (χ p : ℂ))
      UpperHalfPlane.upperHalfPlaneSet)
    (hχB : ∀ p, 0 ≤ χ p ∧ χ p ≤ 1)
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ 1 ψ) (hψB : ∀ t, 0 ≤ ψ t ∧ ψ t ≤ 1)
    (x : ActualPDE.Surface Γ) :
    let D := connectedComponentIn {p : ActualPDE.Surface Γ | 0 < (u p).re} x
    let η (p : ActualPDE.Surface Γ) : ℂ := if p ∈ D then ((χ p * ψ (u p).re : ℝ) : ℂ) else 0
    ∀ (hη : ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift Γ η) UpperHalfPlane.upperHalfPlaneSet),
      tsupport η ⊆ D →
      ∀ p,
        ‖u p‖ ^ 2 * complexSurfaceGradientDensity Γ η hη p ≤
          2 * ‖u p‖ ^ 2 * complexSurfaceGradientDensity Γ (fun q => (χ q : ℂ)) hχ p +
          2 * |(u p).re * deriv ψ (u p).re| ^ 2 * complexSurfaceGradientDensity Γ u hu p := by
  intro D
  have huCont := actual_complex_surface_continuous Γ u hu
  have hU : IsOpen {q : OrbitSurface Γ | 0 < (u q).re} :=
    isOpen_lt continuous_const (Complex.continuous_re.comp huCont)
  let : LocallyPathConnectedSpace (OrbitSurface Γ) :=
    (OrbitSurface.isOpenQuotientMap_projection Γ).isQuotientMap.locallyPathConnectedSpace
  exact actual_open_region_cutoff_weighted_gradient_le Γ u hu huReal χ hχ hχB ψ hψ hψB D hU.connectedComponentIn

end WP.V5.Spectral.Classical
