import Papers.WP.Proof.Geometry.ActualComplexCollarEnergy.ComplexGradientDensity
import Papers.WP.Proof.Spectral.ActualLaplacian.LocalRellich.CoreEnergyPairing
import Papers.WP.Proof.Spectral.CriticalMatching.Trials.LiftLinearity
import Papers.WP.Proof.Spectral.OriginalRayleigh.Actual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.L2Space

/-! The actual coordinate gradient, normalized by the height, is an L² pair
on the literal fundamental domain. Its mutual distances are deck invariant. -/

noncomputable section
set_option autoImplicit false

open Filter MeasureTheory Set
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Spectral.OriginalWeakForm

open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving ActualOperator
open WP.V5.Stage1.FermiCollar WP.V5.Stage1.CriticalTrials
open WP.V5.DenseSpectral.ActualDualEnergy

abbrev GradientPair := EuclideanSpace ℂ (Fin 2)

variable (Γ : Subgroup SL(2, ℝ))

/-- The two actual coordinate derivatives multiplied by the real height. -/
def normalizedLiftGradient (u : ActualPDE.Surface Γ → ℂ) (z : ℍ) : GradientPair :=
  let D := fderiv ℝ (ActualPDE.zeroExtendedLift Γ u) (z : ℂ)
  WithLp.toLp 2 ![z.im • D 1, z.im • D Complex.I]

theorem continuous_normalizedLiftGradient (u : ActualPDE.Surface Γ → ℂ)
    (hu : ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift Γ u) UpperHalfPlane.upperHalfPlaneSet) :
    Continuous (normalizedLiftGradient Γ u) := by
  have hD : Continuous (fun z : ℍ => fderiv ℝ (ActualPDE.zeroExtendedLift Γ u) (z : ℂ)) :=
    (hu.continuousOn_fderiv_of_isOpen UpperHalfPlane.isOpen_upperHalfPlaneSet le_rfl).comp_continuous
      UpperHalfPlane.continuous_coe (fun z => z.im_pos)
  apply (PiLp.continuous_toLp (p := 2) (β := fun _ : Fin 2 => ℂ)).comp
  apply continuous_pi
  intro j
  fin_cases j
  · exact UpperHalfPlane.continuous_im.smul (hD.clm_apply continuous_const)
  · exact UpperHalfPlane.continuous_im.smul (hD.clm_apply continuous_const)

theorem zeroExtendedLift_sub (u v : ActualPDE.Surface Γ → ℂ) :
    ActualPDE.zeroExtendedLift Γ (u - v) =
      ActualPDE.zeroExtendedLift Γ u - ActualPDE.zeroExtendedLift Γ v := by
  funext p
  by_cases hp : 0 < p.im <;> simp [ActualPDE.zeroExtendedLift, hp]

theorem normalizedLiftGradient_sub (u v : ActualPDE.Surface Γ → ℂ)
    (hu : ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift Γ u) UpperHalfPlane.upperHalfPlaneSet)
    (hv : ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift Γ v) UpperHalfPlane.upperHalfPlaneSet)
    (z : ℍ) :
    normalizedLiftGradient Γ (u - v) z = normalizedLiftGradient Γ u z - normalizedLiftGradient Γ v z := by
  have hz := UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds z.im_pos
  have hU := (hu.differentiableOn (by simp)).differentiableAt hz
  have hV := (hv.differentiableOn (by simp)).differentiableAt hz
  rw [normalizedLiftGradient, zeroExtendedLift_sub, fderiv_sub hU hV]
  ext j
  fin_cases j <;> simp [normalizedLiftGradient, smul_sub]

theorem norm_normalizedLiftGradient_sq_eq (u : ActualPDE.Surface Γ → ℂ)
    (hu : ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift Γ u) UpperHalfPlane.upperHalfPlaneSet)
    (z : ℍ) : ‖normalizedLiftGradient Γ u z‖ ^ 2 =
      complexSurfaceGradientDensity Γ u hu (OrbitSurface.projection Γ z) := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, complexSurfaceGradientDensity_projection]
  simp only [normalizedLiftGradient, PiLp.toLp_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, norm_smul, Real.norm_eq_abs, abs_of_pos z.im_pos]
  ring

theorem normalizedLiftGradient_dist_deck (u v : ActualPDE.Surface Γ → ℂ)
    (hu : ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift Γ u) UpperHalfPlane.upperHalfPlaneSet)
    (hv : ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift Γ v) UpperHalfPlane.upperHalfPlaneSet)
    (γ : Γ) (z : ℍ) :
    dist (normalizedLiftGradient Γ u (γ • z)) (normalizedLiftGradient Γ v (γ • z)) =
      dist (normalizedLiftGradient Γ u z) (normalizedLiftGradient Γ v z) := by
  have hUV : ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift Γ (u - v)) UpperHalfPlane.upperHalfPlaneSet := by
    rw [zeroExtendedLift_sub]
    exact hu.sub hv
  rw [dist_eq_norm, dist_eq_norm, ← normalizedLiftGradient_sub Γ u v hu hv,
    ← normalizedLiftGradient_sub Γ u v hu hv]
  have h (p : ℍ) := norm_normalizedLiftGradient_sq_eq Γ (u - v) hUV p
  have hDist : ‖normalizedLiftGradient Γ (u - v) (γ • z)‖ ^ 2 =
      ‖normalizedLiftGradient Γ (u - v) z‖ ^ 2 := by
    rw [h (γ • z), h z, OrbitSurface.projection_smul]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hDist

/-- The ordinary squared `L²` norm with its actual Hilbert-valued representative. -/
theorem norm_toLp_sq_eq_integral {X E : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] {f : X → E} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ ^ 2 = ∫ z, ‖f z‖ ^ 2 ∂μ := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def]
  have he : (fun z => inner ℂ ((hf.toLp f) z) ((hf.toLp f) z)) =ᵐ[μ]
      (fun z => ((‖f z‖ ^ 2 : ℝ) : ℂ)) := by
    filter_upwards [hf.coeFn_toLp] with z hz
    rw [hz, inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
    rfl
  rw [integral_congr_ae he]
  rw [integral_complex_ofReal]
  rfl

variable [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- The actual gradient L² square is the exact dual form on a compact core pair. -/
theorem normalizedLiftGradient_core_energy
    (hG : PartialSpectral.GraphSingleValued (closedDifferentialGraph Γ))
    (p : compactCoreGraph Γ) {u v : ActualPDE.Surface Γ → ℂ}
    (hu : ActualPDE.IsSmoothSquareIntegrable Γ u)
    (hv : MemLp v 2 (ActualPDE.surfaceArea Γ)) (huC : HasCompactSupport u)
    (hDeriv : ∀ z : ℍ, ActualPDE.positiveHyperbolicExpression Γ u z =
      v (OrbitSurface.projection Γ z))
    (huP : hu.2.toLp u = p.val.1) (hvP : hv.toLp v = p.val.2) :
    ∃ hmem : MemLp (normalizedLiftGradient Γ u) 2
        (volume.restrict (OrbitSurface.fundamentalDomain Γ)),
      ‖hmem.toLp (normalizedLiftGradient Γ u)‖ ^ 2 = (energy Γ hG p.val.1).toReal := by
  let μ := (volume : Measure ℍ).restrict (OrbitSurface.fundamentalDomain Γ)
  let π := OrbitSurface.projection Γ
  have hu₁ : ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift Γ u)
      UpperHalfPlane.upperHalfPlaneSet := hu.1.of_le (by simp)
  obtain ⟨e, heC, heK, hePos, he, heI⟩ := exists_compactCore_energy_density_eq_inner Γ p.val
    hu hv huC hDeriv huP hvP
  have hE : ∀ z : ℍ, ‖normalizedLiftGradient Γ u z‖ ^ 2 = e (π z) :=
    fun z => by rw [norm_normalizedLiftGradient_sq_eq Γ u hu₁,
      complexSurfaceGradientDensity_projection, he]
  have hm : MeasurePreserving π μ (ActualPDE.surfaceArea Γ) :=
    ⟨OrbitSurface.measurable_projection Γ,
      (OrbitSurface.area_eq_map_restrict Γ (OrbitSurface.isFundamentalDomain Γ)).symm⟩
  have heL := heC.integrable_of_hasCompactSupport heK (μ := ActualPDE.surfaceArea Γ)
  have hmem : MemLp (normalizedLiftGradient Γ u) 2 μ := by
    apply (memLp_two_iff_integrable_sq_norm (continuous_normalizedLiftGradient Γ u hu₁).aestronglyMeasurable).mpr
    exact (hm.integrable_comp_of_integrable heL).congr (Eventually.of_forall fun z => (hE z).symm)
  refine ⟨hmem, ?_⟩
  have hSub : compactCoreGraph Γ ≤ (laplacian Γ hG).graph := by
    rw [laplacian_graph]
    exact (compactCoreGraph Γ).le_topologicalClosure
  obtain ⟨d, hd, hd'⟩ := (laplacian Γ hG).mem_graph_iff.mp (hSub p.property)
  have hInt : (∫ z, e (π z) ∂μ) = ∫ q, e q ∂ActualPDE.surfaceArea Γ := by
    rw [← hm.map_eq, integral_map hm.measurable.aemeasurable heC.aestronglyMeasurable]
  rw [norm_toLp_sq_eq_integral hmem, integral_congr_ae (Eventually.of_forall hE)]
  change (∫ z, e (π z) ∂μ) = _
  rw [hInt, heI, ← hd, ← hd',
    WP.V5.Spectral.OriginalRayleigh.source_energy_eq_domain_inner Γ hG d,
    ENNReal.toReal_ofReal (laplacian_nonnegative Γ hG d)]

end WP.V5.Spectral.OriginalWeakForm
