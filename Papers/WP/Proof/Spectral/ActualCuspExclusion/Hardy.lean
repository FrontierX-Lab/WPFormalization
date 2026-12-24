import Papers.WP.Proof.Spectral.ActualCuspExclusion.PhysicalHeight
import Papers.WP.Proof.Analysis.CuspHardy.SharpUnitStrip
import Papers.WP.Proof.Geometry.ActualCuspRadialEnergy.Pointwise
import Mathlib.MeasureTheory.Function.L2Space

/-! The sharp Hardy estimate in a genuine unit cusp of the original surface. -/

noncomputable section
set_option autoImplicit false
open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal UpperHalfPlane MatrixGroups

namespace WP.Geometry.HyperbolicCusps

open HyperbolicModel HyperbolicMargulis HyperbolicModel.Axial.AxisClassification
open WP.V5.Spectral.CuspPhysicalArea WP.V5.Spectral.CuspRadialEnergy
open WP.V5.Spectral.CuspHardy WP.V5.Stage1.FermiCollar
open WP.V5.Task2.CriticalMoving

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
variable (P : SL(2, ℝ)) (γ : Γ) (hγ : γ ∈ primitiveParabolics Γ)
  (hFrame : inFrame P γ = unipotent 1 ∨ inFrame P γ = -unipotent 1)

include hγ hFrame

/-- Nonnegative integrable densities in the original area become integrable
densities with the exact physical weight against product Lebesgue measure. -/
theorem actualUnitCuspHeight_integral {s : Set ℝ} (hs : MeasurableSet s) (hSub : s ⊆ Ioi 1)
    (g : OrbitSurface Γ → ℝ) (hg : Measurable g) (hgI : Integrable g (OrbitSurface.area Γ))
    (hg₀ : ∀ q, 0 ≤ g q) :
    let d (p : ℝ × ℝ) := (1 / p.2 ^ 2) * g (actualUnitCuspHeightProjection Γ P p)
    IntegrableOn d (Ico (0 : ℝ) 1 ×ˢ s) (volume.prod volume) ∧
    (∫ q in actualUnitCuspHeightRegion Γ P s, g q ∂OrbitSurface.area Γ) =
      ∫ p in Ico (0 : ℝ) 1 ×ˢ s, d p ∂volume.prod volume := by
  intro d
  have hG := hgI.mono_measure (Measure.restrict_le_self
    (s := actualUnitCuspHeightRegion Γ P s))
  have hdM : Measurable d := Measurable.mul (by fun_prop)
    (hg.comp (measurable_actualUnitCuspHeightProjection Γ P))
  have hd₀ (p : ℝ × ℝ) : 0 ≤ d p :=
    mul_nonneg (div_nonneg zero_le_one (sq_nonneg _)) (hg₀ _)
  have hId (p : ℝ × ℝ) : ENNReal.ofReal (d p) =
      ENNReal.ofReal (1 / p.2 ^ 2) * ENNReal.ofReal (g (actualUnitCuspHeightProjection Γ P p)) :=
    ENNReal.ofReal_mul (div_nonneg zero_le_one (sq_nonneg _))
  have hMeasure := actualUnitCuspHeight_lintegral Γ P γ hγ hFrame hs hSub
    (fun q => ENNReal.ofReal (g q)) hg.ennreal_ofReal
  rw [Measure.volume_eq_prod ℝ ℝ] at hMeasure
  have hd : IntegrableOn d (Ico (0 : ℝ) 1 ×ˢ s) (volume.prod volume) := by
    refine ⟨hdM.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (Eventually.of_forall hd₀)).mpr ?_⟩
    simp only [hId]
    rw [← hMeasure]
    exact (hasFiniteIntegral_iff_ofReal (Eventually.of_forall hg₀)).mp hG.2
  refine ⟨hd, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hg₀) hG.1,
      integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hd₀) hd.1]
  simpa only [hId] using congrArg ENNReal.toReal hMeasure

/-- Sharp original cusp control at any physical height at least one. -/
theorem actualUnitCuspHeight_hardy_at_depth
    (a : ℝ) (ha : 1 ≤ a)
    (u : ActualPDE.Surface Γ → ℂ) (hu : ActualPDE.IsSmoothSquareIntegrable Γ u)
    (huM : Measurable u)
    (e : ActualPDE.Surface Γ → ℝ) (heM : Measurable e)
    (heI : Integrable e (OrbitSurface.area Γ)) (he₀ : ∀ q, 0 ≤ e q)
    (he : ∀ z : ℍ, e (OrbitSurface.projection Γ z) =
      z.im ^ 2 * (‖fderiv ℝ (ActualPDE.zeroExtendedLift Γ u) (z : ℂ) 1‖ ^ 2 +
        ‖fderiv ℝ (ActualPDE.zeroExtendedLift Γ u) (z : ℂ) Complex.I‖ ^ 2)) :
    (∫ q in actualUnitCuspHeightRegion Γ P (Ioi (2 * a)), ‖u q‖ ^ 2 ∂OrbitSurface.area Γ) ≤
      4 * (∫ q in actualUnitCuspHeightRegion Γ P (Ioi a), e q ∂OrbitSurface.area Γ) +
      4 * (∫ q in actualUnitCuspHeightRegion Γ P (Ioc a (2 * a)), ‖u q‖ ^ 2 ∂OrbitSurface.area Γ) := by
  have haPos : 0 < a := zero_lt_one.trans_le ha
  let f (p : ℝ × ℝ) := u (actualUnitCuspHeightProjection Γ P p)
  let fp := radialDerivative Γ u P 0
  let g (q : OrbitSurface Γ) := ‖u q‖ ^ 2
  have hgM : Measurable g := huM.norm.pow_const 2
  have hgI : Integrable g (OrbitSurface.area Γ) :=
    (memLp_two_iff_integrable_sq_norm hu.2.aestronglyMeasurable).mp hu.2
  have hg₀ (q : OrbitSurface Γ) : 0 ≤ g q := sq_nonneg _
  have hBase : Ioi a ⊆ Ioi (1 : ℝ) := Ioi_subset_Ioi ha
  have hG1 := actualUnitCuspHeight_integral Γ P γ hγ hFrame (s := Ioi a)
    measurableSet_Ioi hBase g hgM hgI hg₀
  have hG2 := actualUnitCuspHeight_integral Γ P γ hγ hFrame (s := Ioi (2 * a))
    measurableSet_Ioi (Ioi_subset_Ioi (by linarith)) g hgM hgI hg₀
  have hGB := actualUnitCuspHeight_integral Γ P γ hγ hFrame (s := Ioc a (2 * a))
    measurableSet_Ioc (Ioc_subset_Ioi_self.trans hBase) g hgM hgI hg₀
  have hE1 := actualUnitCuspHeight_integral Γ P γ hγ hFrame (s := Ioi a)
    measurableSet_Ioi hBase e heM heI he₀
  have hMfun : (fun p : ℝ × ℝ => (1 / p.2 ^ 2) * g (actualUnitCuspHeightProjection Γ P p)) =
      (fun p : ℝ × ℝ => ‖f p‖ ^ 2 / p.2 ^ 2) := by
    funext p
    change (1 / p.2 ^ 2) * ‖f p‖ ^ 2 = ‖f p‖ ^ 2 / p.2 ^ 2
    rw [one_div, div_eq_inv_mul]
  rw [hMfun] at hG1 hG2 hGB
  have hU : ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift Γ u) UpperHalfPlane.upperHalfPlaneSet :=
    hu.1.of_le (by simp)
  have hDU : ContinuousOn fp {p : ℝ × ℝ | 0 < (0 : ℝ) + p.2} :=
    radialDerivative_continuousOn Γ u P 0 hU
  have hD (x y : ℝ) (hy : a ≤ y) : HasDerivAt (fun t : ℝ => f (x,t)) (fp (x,y)) y :=
    actual_radial_hasDerivAt Γ u P 0 x y (by simpa using haPos.trans_le hy) hU
  have hCD (x : ℝ) : ContinuousOn (fun y : ℝ => fp (x,y)) (Ici a) :=
    hDU.comp (continuous_const.prodMk continuous_id).continuousOn (fun y hy => by
      change 0 < (0 : ℝ) + y
      simpa using haPos.trans_le hy)
  have hDom (p : ℝ × ℝ) (hp : p ∈ Ico (0 : ℝ) 1 ×ˢ Ioi a) :
      ‖fp p‖ ^ 2 ≤ (1 / p.2 ^ 2) * e (actualUnitCuspHeightProjection Γ P p) := by
    have hp₀ : 0 < 0 + p.2 := by simpa using haPos.trans hp.2
    have h := radial_energy_le_gradient Γ u P 0 p hp₀ hU
    let z : ℍ := P • physicalPoint 0 p
    have he' : complexSurfaceGradientDensity Γ u hU (OrbitSurface.projection Γ z) =
        e (OrbitSurface.projection Γ z) := by
      rw [he z, complexSurfaceGradientDensity_projection]
    simpa only [zero_add, he', z, actualUnitCuspHeightProjection] using h
  have hRp : IntegrableOn (fun p : ℝ × ℝ => ‖fp p‖ ^ 2)
      (Ico (0 : ℝ) 1 ×ˢ Ioi a) (volume.prod volume) := by
    apply hE1.1.mono'
    · apply ((hDU.norm.pow 2).mono ?_).aestronglyMeasurable
        (measurableSet_Ico.prod measurableSet_Ioi)
      intro p hp
      have hy : 0 < p.2 := haPos.trans hp.2
      simpa using hy
    · filter_upwards [ae_restrict_mem (measurableSet_Ico.prod measurableSet_Ioi)] with p hp
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (‖fp p‖))]
      exact hDom p hp
  have hRbound :
      (∫ p in Ico (0 : ℝ) 1 ×ˢ Ioi a, ‖fp p‖ ^ 2 ∂volume.prod volume) ≤
      ∫ q in actualUnitCuspHeightRegion Γ P (Ioi a), e q ∂OrbitSurface.area Γ := by
    rw [hE1.2]
    exact integral_mono_ae hRp hE1.1
      ((ae_restrict_mem (measurableSet_Ico.prod measurableSet_Ioi)).mono hDom)
  rw [hG2.2, hGB.2]
  exact (complex_cusp_hardy_in_strip_at_height a haPos f fp hD hCD hG1.1 hRp).trans
    (add_le_add_left (mul_le_mul_of_nonneg_left hRbound (by norm_num)) _)

/-- The sharp original cusp bound from height one to height two. -/
theorem actualUnitCuspHeight_hardy
    (u : ActualPDE.Surface Γ → ℂ) (hu : ActualPDE.IsSmoothSquareIntegrable Γ u)
    (huM : Measurable u)
    (e : ActualPDE.Surface Γ → ℝ) (heM : Measurable e)
    (heI : Integrable e (OrbitSurface.area Γ)) (he₀ : ∀ q, 0 ≤ e q)
    (he : ∀ z : ℍ, e (OrbitSurface.projection Γ z) =
      z.im ^ 2 * (‖fderiv ℝ (ActualPDE.zeroExtendedLift Γ u) (z : ℂ) 1‖ ^ 2 +
        ‖fderiv ℝ (ActualPDE.zeroExtendedLift Γ u) (z : ℂ) Complex.I‖ ^ 2)) :
    (∫ q in actualUnitCuspHeightRegion Γ P (Ioi 2), ‖u q‖ ^ 2 ∂OrbitSurface.area Γ) ≤
      4 * (∫ q in actualUnitCuspHeightRegion Γ P (Ioi 1), e q ∂OrbitSurface.area Γ) +
      4 * (∫ q in actualUnitCuspHeightRegion Γ P (Ioc 1 2), ‖u q‖ ^ 2 ∂OrbitSurface.area Γ) := by
  simpa using actualUnitCuspHeight_hardy_at_depth Γ P γ hγ hFrame 1 le_rfl
    u hu huM e heM heI he₀ he

end WP.Geometry.HyperbolicCusps
