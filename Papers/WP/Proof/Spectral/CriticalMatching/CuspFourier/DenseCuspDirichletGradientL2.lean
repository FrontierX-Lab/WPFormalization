import Papers.WP.Proof.Spectral.CriticalMatching.CuspFourier.DenseCuspDirichletZeroExtension
import Papers.WP.Proof.Geometry.ActualWeakGradient.FiniteLinearSupport
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-! The actual cotangent density of the original complex Dirichlet form
as two Hilbert-space coordinates on the same fundamental domain. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.Stage1.DenseCuspZero

open MeasureTheory Set Filter
open scoped UpperHalfPlane MatrixGroups ENNReal _root_.Topology
open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving
open WP.V5.Stage1.FermiCollar WP.V5.Stage1.FermiCollar.ClassicalTargets
open WP.Spectral.RelativeGeodesic

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

abbrev CoreDerivativeL2 := Lp ℂ 2 ((volume : Measure ℍ).restrict (OrbitSurface.fundamentalDomain Γ))

abbrev CoreGradientL2 := WithLp 2 (CoreDerivativeL2 Γ × CoreDerivativeL2 Γ)

/-- Conversion of either genuine weak Euclidean derivative to the
actual hyperbolic cotangent component, with density one in the norm. -/
def coreWeightedDerivative (g : Plane → ℂ) (z : ℍ) : ℂ := (z.im : ℂ) * g (z.re, z.im)

private theorem weighted_derivative_square (g : Plane → ℂ) (z : ℍ) :
    ‖coreWeightedDerivative g z‖^2 = z.im^2 * ‖g (z.re, z.im)‖^2 := by
  unfold coreWeightedDerivative
  rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg z.im_pos.le]

private theorem actual_weak_derivative_lift_aestronglyMeasurable {g : Plane → ℂ}
    (hg : LocallyIntegrableOn g upperPlane volume) :
    AEStronglyMeasurable (fun z : ℍ => g (z.re, z.im)) volume := by
  have h := hg.aestronglyMeasurable
  have hm : Measurable (fun z : ℍ => h.mk g (z.re, z.im)) :=
    h.measurable_mk.comp (UpperHalfPlane.continuous_re.prodMk UpperHalfPlane.continuous_im).measurable
  refine ⟨_,hm.stronglyMeasurable,?_⟩
  have hAE := (ae_restrict_iff' (isOpen_lt continuous_const continuous_snd).measurableSet).mp h.ae_eq_mk
  filter_upwards [upperHalfPlane_ae_of_plane_ae hAE] with z hz
  exact hz z.im_pos

private theorem weighted_derivative_memLp_of_energy_le {g : Plane → ℂ} {B : ℝ≥0∞}
    (hg : LocallyIntegrableOn g upperPlane volume) (hB : B < ⊤)
    (h : (∫⁻ z in OrbitSurface.fundamentalDomain Γ, ENNReal.ofReal (‖coreWeightedDerivative g z‖^2)) ≤ B) :
    MemLp (coreWeightedDerivative g) 2 ((volume : Measure ℍ).restrict (OrbitSurface.fundamentalDomain Γ)) := by
  let μ := (volume : Measure ℍ).restrict (OrbitSurface.fundamentalDomain Γ)
  have hs : AEStronglyMeasurable (coreWeightedDerivative g) μ :=
    ((Complex.continuous_ofReal.comp UpperHalfPlane.continuous_im).aestronglyMeasurable.mul
      (actual_weak_derivative_lift_aestronglyMeasurable hg)).mono_measure Measure.restrict_le_self
  rw [memLp_iff]
  change eLpNorm (coreWeightedDerivative g) 2 μ < ⊤
  have hEq : eLpNorm (coreWeightedDerivative g) 2 μ ^ (2 : ℕ) =
      ∫⁻ z, ENNReal.ofReal (‖coreWeightedDerivative g z‖^2) ∂μ := by
    simpa [ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm] using
      eLpNorm_nnreal_pow_eq_lintegral (p := (2 : NNReal)) (by norm_num) hs
  apply lt_top_iff_ne_top.mpr
  intro hTop
  rw [hTop, ENNReal.top_pow (by norm_num)] at hEq
  exact (not_le_of_gt hB) (hEq.trans_le h)

/-- Both genuine weak derivatives of the same finite-energy function
are in the corresponding physical cotangent L² spaces. -/
theorem original_weak_gradient_components_memLp
    {u : ActualPDE.Surface Γ → ℂ} {gx gy : Plane → ℂ} (h : IsWeakGradient Γ u gx gy)
    (hE : weakEnergy Γ u < ⊤) :
    MemLp (coreWeightedDerivative gx) 2 (volume.restrict (OrbitSurface.fundamentalDomain Γ)) ∧
    MemLp (coreWeightedDerivative gy) 2 (volume.restrict (OrbitSurface.fundamentalDomain Γ)) := by
  rw [weakEnergy_eq_gradientEnergy Γ h] at hE
  constructor
  · apply weighted_derivative_memLp_of_energy_le Γ h.2.1 hE
    apply lintegral_mono
    intro z
    dsimp only
    rw [weighted_derivative_square]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) (sq_nonneg _))
  · apply weighted_derivative_memLp_of_energy_le Γ h.2.2.1 hE
    apply lintegral_mono
    intro z
    dsimp only
    rw [weighted_derivative_square]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) (sq_nonneg _))

/-- Package two physical cotangent components without requiring a choice
of scalar function representative. -/
def weightedGradientVector (gx gy : Plane → ℂ)
    (hx : MemLp (coreWeightedDerivative gx) 2 (volume.restrict (OrbitSurface.fundamentalDomain Γ)))
    (hy : MemLp (coreWeightedDerivative gy) 2 (volume.restrict (OrbitSurface.fundamentalDomain Γ))) :
    CoreGradientL2 Γ := WithLp.toLp 2 (hx.toLp _, hy.toLp _)

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
theorem coreWeightedDerivative_add (g h : Plane → ℂ) :
    coreWeightedDerivative (g+h) = coreWeightedDerivative g + coreWeightedDerivative h := by
  funext z
  exact mul_add _ _ _

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
theorem coreWeightedDerivative_smul (a : ℂ) (g : Plane → ℂ) :
    coreWeightedDerivative (a • g) = a • coreWeightedDerivative g := by
  funext z
  simp only [coreWeightedDerivative, Pi.smul_apply, smul_eq_mul]
  ring

/-- The genuine Hilbert norm has the original area and cotangent density. -/
theorem weightedGradientVector_norm_sq (gx gy : Plane → ℂ)
    (hx : MemLp (coreWeightedDerivative gx) 2 (volume.restrict (OrbitSurface.fundamentalDomain Γ)))
    (hy : MemLp (coreWeightedDerivative gy) 2 (volume.restrict (OrbitSurface.fundamentalDomain Γ))) :
    ENNReal.ofReal (‖weightedGradientVector Γ gx gy hx hy‖^2) = gradientEnergy Γ gx gy := by
  let μ := (volume : Measure ℍ).restrict (OrbitSurface.fundamentalDomain Γ)
  have hMeas : AEMeasurable (fun z : ℍ => ENNReal.ofReal (‖coreWeightedDerivative gx z‖^2)) μ :=
    (hx.aestronglyMeasurable.norm.pow 2).aemeasurable.ennreal_ofReal
  rw [weightedGradientVector, WithLp.prod_norm_sq_eq_of_L2, WithLp.toLp_fst, WithLp.toLp_snd,
    ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
    ← l2_square_mass_eq μ hx, ← l2_square_mass_eq μ hy, ← lintegral_add_left' hMeas]
  apply lintegral_congr
  intro z
  rw [weighted_derivative_square, weighted_derivative_square,
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← mul_add]

/-- Package the two original weak components as one point of a complex
Hilbert space. The membership proof is fixed by their genuine energy. -/
def originalGradientVector {u : ActualPDE.Surface Γ → ℂ} {gx gy : Plane → ℂ}
    (h : IsWeakGradient Γ u gx gy) (hE : weakEnergy Γ u < ⊤) : CoreGradientL2 Γ :=
  let hMem := original_weak_gradient_components_memLp Γ h hE
  weightedGradientVector Γ gx gy hMem.1 hMem.2

/-- The square of the genuine Hilbert norm is exactly the original weak
Dirichlet energy on the same surface and with its physical density. -/
theorem originalGradientVector_norm_sq {u : ActualPDE.Surface Γ → ℂ} {gx gy : Plane → ℂ}
    (h : IsWeakGradient Γ u gx gy) (hE : weakEnergy Γ u < ⊤) :
    ENNReal.ofReal (‖originalGradientVector Γ h hE‖^2) = weakEnergy Γ u := by
  rw [originalGradientVector, weightedGradientVector_norm_sq, weakEnergy_eq_gradientEnergy Γ h]

end WP.V5.Stage1.DenseCuspZero
