import Papers.WP.Proof.Geometry.ActualFiniteNeckDirichlet.DisjointSimpleNecks
import Papers.WP.Proof.Geometry.ActualWeakGradient.ActualC1FormEnergy

/-! The neck forcing is an actual energy bound for the SAME closed
differential graph, with its genuine L2 representative. The sole ordinary
input is the previously approved actual form dictionary. -/

noncomputable section

open MeasureTheory Set
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Stage1.FermiCollar

open ClassicalTargets WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving
open Axial Axial.Classification Axial.CyclicCoordinates
open WP.External.ShortLoopStraighteningGeometry

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
theorem actual_complex_density_projection_eq_plane
    (u : ActualPDE.Surface Γ → ℂ)
    (hu : ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift Γ u) UpperHalfPlane.upperHalfPlaneSet)
    (z : ℍ) :
    complexSurfaceGradientDensity Γ u hu (OrbitSurface.projection Γ z) =
      z.im ^ 2 * (‖fderiv ℝ (planeLift Γ u) (z.re, z.im) (1, 0)‖ ^ 2 +
        ‖fderiv ℝ (planeLift Γ u) (z.re, z.im) (0, 1)‖ ^ 2) := by
  have hp : ContDiffOn ℝ 1 (planeLift Γ u) upperPlane := by
    have heq : planeLift Γ u =
        ActualPDE.zeroExtendedLift Γ u ∘ Complex.equivRealProdCLM.symm := rfl
    rw [heq]
    exact hu.comp Complex.equivRealProdCLM.symm.contDiff.contDiffOn (fun _ hp => hp)
  have hdiff : DifferentiableAt ℝ (planeLift Γ u) (z.re, z.im) :=
    (hp.differentiableOn (by norm_num)).differentiableAt
    ((isOpen_lt continuous_const continuous_snd).mem_nhds z.im_pos)
  have h := hdiff.hasFDerivAt.comp (z : ℂ) Complex.equivRealProdCLM.hasFDerivAt
  have hfun : planeLift Γ u ∘ Complex.equivRealProdCLM = ActualPDE.zeroExtendedLift Γ u := rfl
  rw [hfun] at h
  have h1 : fderiv ℝ (ActualPDE.zeroExtendedLift Γ u) (z : ℂ) 1 =
      fderiv ℝ (planeLift Γ u) (z.re, z.im) (1, 0) := by rw [h.fderiv]; rfl
  have hI : fderiv ℝ (ActualPDE.zeroExtendedLift Γ u) (z : ℂ) Complex.I =
      fderiv ℝ (planeLift Γ u) (z.re, z.im) (0, 1) := by rw [h.fderiv]; rfl
  rw [complexSurfaceGradientDensity_projection, h1, hI]

theorem actual_smooth_closed_energy_eq_surface_integral
    (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph Γ))
    (u : ActualPDE.Surface Γ → ℂ) (hu : ActualPDE.IsSmoothSquareIntegrable Γ u) :
    WP.V5.DenseSpectral.ActualDualEnergy.energy Γ hG (hu.2.toLp u) =
      ∫⁻ p, ENNReal.ofReal (complexSurfaceGradientDensity Γ u (hu.1.of_le (by simp)) p)
        ∂OrbitSurface.area Γ := by
  have hC1 : ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift Γ u)
      UpperHalfPlane.upperHalfPlaneSet := hu.1.of_le (by simp)
  rw [actual_smooth_closed_form_energy Γ hG u hu]
  unfold gradientEnergy
  rw [OrbitSurface.area, OrbitSurface.areaFrom,
    lintegral_map ((continuous_complexSurfaceGradientDensity Γ u hC1).measurable.ennreal_ofReal)
      (OrbitSurface.measurable_projection Γ)]
  apply lintegral_congr_ae
  exact Filter.Eventually.of_forall fun z => by
    change ENNReal.ofReal (z.im ^ 2 *
      (‖fderiv ℝ (planeLift Γ u) (z.re, z.im) (1, 0)‖ ^ 2 +
        ‖fderiv ℝ (planeLift Γ u) (z.re, z.im) (0, 1)‖ ^ 2)) =
      ENNReal.ofReal (complexSurfaceGradientDensity Γ u hC1 (OrbitSurface.projection Γ z))
    exact congrArg ENNReal.ofReal (actual_complex_density_projection_eq_plane Γ u hC1 z).symm

/-- Finite genuine disjoint simple loops, their actual lifts and actual lengths
supply ALL geometric inputs. The conclusion concerns the original SAME closed
operator energy. Different core/neck averages are not identified by a field. -/
theorem actual_simple_necks_closed_graph_energy_bound {ι : Type*} [Fintype ι]
    (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph Γ))
    (u : ActualPDE.Surface Γ → ℂ) (hu : ActualPDE.IsSmoothSquareIntegrable Γ u)
    (f : ι → ClosedLoop (OrbitSurface Γ)) (hf : ∀ i, (f i).Simple)
    (F : ι → C(unitInterval, ℍ))
    (hF : ∀ i t, OrbitSurface.projection Γ (F i t) = (f i).map t)
    (gamma : ι → Γ) (hend : ∀ i, F i 1 = (gamma i : SL(2, ℝ)) • F i 0)
    (hgamma : ∀ i, 2 < |Matrix.trace (gamma i : SL(2, ℝ)).val|)
    (haxes : Pairwise (fun i j => Disjoint
      (OrbitSurface.projection Γ '' range (hyperbolicAxis (gamma i) (hgamma i)))
      (OrbitSurface.projection Γ '' range (hyperbolicAxis (gamma j) (hgamma j)))))
    (R : ι → ℝ) (hR : ∀ i, 0 < R i)
    (hwidth : ∀ i, R i ≤ Real.arsinh
      (1 / Real.sinh (translationLength (gamma i : SL(2, ℝ)) / 2))) :
    let ell := fun i => translationLength (gamma i : SL(2, ℝ))
    let A := fun i => conjugator (gamma i) (hgamma i)
    (∑ i, ENNReal.ofReal (conductance (ell i) (R i) *
      ‖complexAngularAverage (complexConjugatedFermiPullback Γ u (A i) (ell i)) (R i) -
        complexAngularAverage (complexConjugatedFermiPullback Γ u (A i) (ell i)) (-R i)‖ ^ 2)) ≤
      WP.V5.DenseSpectral.ActualDualEnergy.energy Γ hG (hu.2.toLp u) := by
  rw [actual_smooth_closed_energy_eq_surface_integral Γ hG u hu]
  apply finite_actual_neck_energy_bound Γ u (hu.1.of_le (by simp))
    (fun i => conjugator (gamma i) (hgamma i))
    (fun i => translationLength (gamma i : SL(2, ℝ))) R
    (fun i => translationLength_pos (gamma i) (hgamma i)) hR
  · intro i
    exact actual_simple_collar_period_strip_injective Γ (f i) (hf i) (F i) (hF i)
      (gamma i) (hend i) (hgamma i) (R i) (hwidth i)
  · intro i j hij
    exact actual_simple_neck_images_disjoint Γ (f i) (f j) (hf i) (hf j) (F i) (F j)
      (hF i) (hF j) (gamma i) (gamma j) (hend i) (hend j) (hgamma i) (hgamma j)
      (haxes hij) (R i) (R j) (hwidth i) (hwidth j)

end WP.V5.Stage1.FermiCollar
