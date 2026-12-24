import Papers.WP.Proof.Spectral.OriginalWeakForm.ActualFormGradientLimit
import Papers.WP.Proof.Spectral.OriginalWeakForm.PhysicalPlaneMeasure
import Papers.WP.Proof.Spectral.ActualLaplacian.LocalRellich.BallLiftIntegrals

/-! Exact local estimates for the original normalized coordinate gradients,
with the original hyperbolic measure and the actual quotient projection. -/

noncomputable section
set_option autoImplicit false

open Filter MeasureTheory Set Metric
open scoped UpperHalfPlane MatrixGroups ENNReal Topology

namespace WP.V5.Spectral.OriginalWeakForm

open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving ActualOperator
open WP.V5.Stage1.FermiCollar WP.V5.Stage1.FermiCollar.ClassicalTargets
open WP.V5.Spectral.FilledWeightArea

/-- The ordinary inverse coordinate map, totalized only outside the open half-plane. -/
def pointAtPlane (p : Plane) : ℍ := UpperHalfPlane.ofComplex (Complex.measurableEquivRealProd.symm p)

theorem measurable_pointAtPlane : Measurable pointAtPlane :=
  original_ofComplex_measurable.comp Complex.measurableEquivRealProd.symm.measurable

@[simp] theorem pointAtPlane_coordinates (z : ℍ) : pointAtPlane (planeCoordinates z) = z := by
  unfold pointAtPlane
  rw [show Complex.measurableEquivRealProd.symm (planeCoordinates z) = (z : ℂ) from rfl]
  exact UpperHalfPlane.ofComplex_apply z

theorem pointAtPlane_of_upper {p : Plane} (h : p ∈ upperPlane) :
    planeCoordinates (pointAtPlane p) = p := by
  change 0 < p.2 at h
  have hp : 0 < (Complex.measurableEquivRealProd.symm p).im := h
  unfold pointAtPlane planeCoordinates
  rw [UpperHalfPlane.ofComplex_apply_of_im_pos hp]
  exact Prod.eta p

theorem isCompact_preimage_planeCoordinates {K : Set Plane} (hK : IsCompact K)
    (hKU : K ⊆ upperPlane) : IsCompact (planeCoordinates ⁻¹' K) := by
  have hE : Topology.IsEmbedding planeCoordinates :=
    Complex.equivRealProdCLM.toHomeomorph.isEmbedding.comp UpperHalfPlane.isOpenEmbedding_coe.isEmbedding
  exact hE.isInducing.isCompact_preimage' hK (by rwa [range_planeCoordinates])

variable (Γ : Subgroup SL(2, ℝ))

/-- The plane derivatives are the exact derivatives of the original complex
lift, read using the two standard coordinate basis vectors. -/
theorem planeLift_fderiv_pair (u : ActualPDE.Surface Γ → ℂ)
    (hu : ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift Γ u) UpperHalfPlane.upperHalfPlaneSet)
    (z : ℍ) :
    fderiv ℝ (planeLift Γ u) (planeCoordinates z) (1, 0) =
      fderiv ℝ (ActualPDE.zeroExtendedLift Γ u) (z : ℂ) 1 ∧
    fderiv ℝ (planeLift Γ u) (planeCoordinates z) (0, 1) =
      fderiv ℝ (ActualPDE.zeroExtendedLift Γ u) (z : ℂ) Complex.I := by
  let e := Complex.equivRealProdCLM.symm.toContinuousLinearMap
  have hF := (hu.differentiableOn (by simp)).differentiableAt
      (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds z.im_pos)
  have hD : HasFDerivAt (planeLift Γ u)
      ((fderiv ℝ (ActualPDE.zeroExtendedLift Γ u) (z : ℂ)).comp e) (planeCoordinates z) := by
    exact hF.hasFDerivAt.comp (planeCoordinates z) e.hasFDerivAt
  rw [hD.fderiv]
  exact ⟨rfl, rfl⟩

/-- Recover a Euclidean-coordinate component from a normalized vector. -/
def planeGradientComponent (g : ℍ → GradientPair) (j : Fin 2) (p : Plane) : ℂ :=
  p.2⁻¹ • g (pointAtPlane p) j

theorem planeGradientComponent_coordinates (g : ℍ → GradientPair) (j : Fin 2) (z : ℍ) :
    planeGradientComponent g j (planeCoordinates z) = z.im⁻¹ • g z j := by
  unfold planeGradientComponent
  rw [pointAtPlane_coordinates]
  rfl

theorem measurable_planeGradientComponent {g : ℍ → GradientPair} (hg : Measurable g) (j : Fin 2) :
    Measurable (planeGradientComponent g j) := by
  unfold planeGradientComponent
  exact measurable_snd.inv.smul ((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℂ) j).measurable.comp
    (hg.comp measurable_pointAtPlane))

theorem planeGradientComponent_of_smooth (u : ActualPDE.Surface Γ → ℂ)
    (hu : ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift Γ u) UpperHalfPlane.upperHalfPlaneSet)
    {p : Plane} (hp : p ∈ upperPlane) :
    planeGradientComponent (normalizedLiftGradient Γ u) 0 p = fderiv ℝ (planeLift Γ u) p (1, 0) ∧
    planeGradientComponent (normalizedLiftGradient Γ u) 1 p = fderiv ℝ (planeLift Γ u) p (0, 1) := by
  let z := pointAtPlane p
  have hz : planeCoordinates z = p := pointAtPlane_of_upper hp
  rw [← hz, planeGradientComponent_coordinates, planeGradientComponent_coordinates]
  obtain ⟨hX,hY⟩ := planeLift_fderiv_pair Γ u hu z
  simp only [hX, hY, normalizedLiftGradient, PiLp.toLp_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, smul_smul, inv_mul_cancel₀ z.im_ne_zero, one_smul, and_self]

variable [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- The actual hyperbolic square gradient on an upstairs closed ball is
bounded by the same gradient square on the original fundamental domain. -/
theorem normalizedLiftGradient_local_square_bound (o : ℍ) (r : ℝ) :
    ∃ N : ℕ, ∀ u : ActualPDE.Surface Γ → ℂ,
      ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift Γ u) UpperHalfPlane.upperHalfPlaneSet →
      (∫⁻ z in closedBall o r, ENNReal.ofReal (‖normalizedLiftGradient Γ u z‖ ^ 2)) ≤
        (N : ℝ≥0∞) * ∫⁻ z in OrbitSurface.fundamentalDomain Γ,
          ENNReal.ofReal (‖normalizedLiftGradient Γ u z‖ ^ 2) := by
  obtain ⟨N,hN⟩ := exists_lintegral_lift_closedBall_le_quotient Γ o r
  refine ⟨N, fun u hu => ?_⟩
  let e := fun q => ENNReal.ofReal (complexSurfaceGradientDensity Γ u hu q)
  let π := OrbitSurface.projection Γ
  have he : Measurable e := (continuous_complexSurfaceGradientDensity Γ u hu).measurable.ennreal_ofReal
  have hE : (fun z : ℍ => ENNReal.ofReal (‖normalizedLiftGradient Γ u z‖ ^ 2)) = e ∘ π :=
    funext fun z => congrArg ENNReal.ofReal (norm_normalizedLiftGradient_sq_eq Γ u hu z)
  have hμ : MeasurePreserving π (volume.restrict (OrbitSurface.fundamentalDomain Γ))
      (OrbitSurface.area Γ) :=
    ⟨OrbitSurface.measurable_projection Γ,
      (OrbitSurface.area_eq_map_restrict Γ (OrbitSurface.isFundamentalDomain Γ)).symm⟩
  rw [hE]
  have h := hN e he
  rw [← hμ.lintegral_comp he] at h
  exact h

end WP.V5.Spectral.OriginalWeakForm
