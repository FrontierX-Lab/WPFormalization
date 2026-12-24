import Papers.WP.Proof.Spectral.CriticalMatching.CuspFourier.DenseCuspDirichlet
import Papers.WP.Proof.Spectral.CriticalMatching.Trials.CompactCoreDensity
import Papers.WP.Proof.Geometry.ActualComplexCollarEnergy.ComplexGradientDensity

/-! Density of the original Dirichlet form domain in the actual core
Hilbert space used by the spectral step of Appendix R.2. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.Stage1.DenseCuspZero

open Filter MeasureTheory Set
open scoped UpperHalfPlane MatrixGroups ENNReal _root_.Topology
open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving
open WP.V5.Stage1.FermiCollar WP.V5.Stage1.FermiCollar.ClassicalTargets
open WP.Spectral.RelativeGeodesic

variable {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

local notation "area" => ActualPDE.surfaceArea Γ

/-- Each compactly supported smooth test has finite original weak energy. -/
theorem actual_compact_smooth_weakEnergy_finite
    (_hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph Γ))
    (f : ActualPDE.Surface Γ → ℂ) (hf : ActualPDE.IsSmoothSquareIntegrable Γ f)
    (hc : HasCompactSupport f) : weakEnergy Γ f < ⊤ := by
  let F := ActualPDE.zeroExtendedLift Γ f
  have hF : ContDiffOn ℝ 1 F UpperHalfPlane.upperHalfPlaneSet := hf.1.of_le (by simp)
  let density := complexSurfaceGradientDensity Γ f hF
  have hCont : Continuous density := continuous_complexSurfaceGradientDensity Γ f hF
  have hNonneg (x : ActualPDE.Surface Γ) : 0 ≤ density x := by
    obtain ⟨z, rfl⟩ := OrbitSurface.projection_surjective Γ x
    rw [show density (OrbitSurface.projection Γ z) =
      z.im ^ 2 * (‖fderiv ℝ F (z : ℂ) 1‖ ^ 2 + ‖fderiv ℝ F (z : ℂ) Complex.I‖ ^ 2)
      from complexSurfaceGradientDensity_projection Γ f hF z]
    positivity
  have hCompact : HasCompactSupport density := hc.mono' (by
    intro x hx
    by_contra hOutside
    obtain ⟨z, rfl⟩ := OrbitSurface.projection_surjective Γ x
    have hZero := WP.V5.Stage1.MarkedQuotientTransport.lift_eventually_zero Γ f z hOutside
    apply hx
    change complexSurfaceGradientDensity Γ f hF (OrbitSurface.projection Γ z) = 0
    rw [complexSurfaceGradientDensity_projection, hZero.fderiv_eq (𝕜 := ℝ)]
    simp)
  have hFin : (∫⁻ x, ENNReal.ofReal (density x) ∂OrbitSurface.area Γ) < ⊤ :=
    lt_top_iff_ne_top.mpr ((lintegral_ofReal_ne_top_iff_integrable
      hCont.aestronglyMeasurable (Eventually.of_forall hNonneg)).mpr
        (hCont.integrable_of_hasCompactSupport hCompact))
  rw [OrbitSurface.area_eq_map_restrict Γ (OrbitSurface.isFundamentalDomain Γ),
    lintegral_map hCont.measurable.ennreal_ofReal (OrbitSurface.measurable_projection Γ)] at hFin
  rw [actual_smooth_weakEnergy_eq_gradient Γ f hf, gradientEnergy]
  refine lt_of_eq_of_lt (lintegral_congr fun z => ?_) hFin
  have hAt : DifferentiableAt ℝ F (z : ℂ) := (hF.differentiableOn (by norm_num)).differentiableAt
    (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds z.im_pos)
  have hPlane := hAt.hasFDerivAt.comp (z.re, z.im) Complex.equivRealProdCLM.symm.hasFDerivAt
  change HasFDerivAt (planeLift Γ f) _ (z.re, z.im) at hPlane
  change ENNReal.ofReal (z.im ^ 2 * (‖fderiv ℝ (planeLift Γ f) (z.re, z.im) (1, 0)‖ ^ 2 +
      ‖fderiv ℝ (planeLift Γ f) (z.re, z.im) (0, 1)‖ ^ 2)) =
    ENNReal.ofReal (complexSurfaceGradientDensity Γ f hF (OrbitSurface.projection Γ z))
  rw [hPlane.fderiv, complexSurfaceGradientDensity_projection]
  rfl

/-- The actual zero-extension Dirichlet form domain is dense in the
interior-area Hilbert space of the original core. Every approximating
function is a genuine compact-interior smooth test. -/
theorem original_coreDirichlet_form_dense (M : Set (ActualPDE.Surface Γ))
    (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph Γ)) :
    Dense {v : Lp ℂ 2 ((area).restrict (interior M)) |
      ∃ (f : ActualPDE.Surface Γ → ℂ) (hf : MemLp f 2 ((area).restrict (interior M))),
        hf.toLp f = v ∧ HasCoreDirichletForm M f} := by
  apply (ActualOperator.compactInteriorTests_dense Γ (interior M) isOpen_interior).mono
  rintro v ⟨f, hf, hfv, hfSmooth, hc, hs⟩
  have he := actual_compact_smooth_weakEnergy_finite hG f hfSmooth hc
  exact ⟨f, hf, hfv, hasCoreDirichletForm_of_smooth hfSmooth hc hs he⟩

end WP.V5.Stage1.DenseCuspZero
