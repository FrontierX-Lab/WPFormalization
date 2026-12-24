import Papers.WP.Proof.Spectral.OriginalWeakForm.ActualGradientLocalConvergence
import Papers.WP.Proof.Spectral.OriginalWeakForm.PlaneProjectionDomination
import Papers.WP.Proof.Geometry.ActualFramedCyclicWeak.ActualCyclicLiftWeakGradient
import Papers.WP.Proof.Geometry.ActualWeakGradient.CompleteWeakEnergy
import Mathlib.Analysis.InnerProductSpace.LinearMap

/-! The actual weak derivative on the upper plane is a genuine deck
covector, and its normalized components preserve the mixed energy pair. -/

noncomputable section
set_option autoImplicit false

open Set Filter MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal ComplexConjugate

namespace WP.V5.Spectral.OriginalWeakForm

open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving ActualOperator
open WP.V5.Stage1.FermiCollar WP.V5.Stage1.FermiCollar.ClassicalTargets

/-- Represent the two actual normalized cotangent components in their Euclidean space. -/
def pair (a b : ℂ) : GradientPair := WithLp.toLp 2 ![a,b]

@[simp] theorem pair_zero (a b : ℂ) : pair a b 0 = a := rfl
@[simp] theorem pair_one (a b : ℂ) : pair a b 1 = b := rfl

theorem norm_pair_sq (a b : ℂ) : ‖pair a b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, pair_zero, pair_one]

theorem pair_inner (a b a' b' : ℂ) : inner ℂ (pair a b) (pair a' b') = conj a * a' + conj b * b' := by
  simp only [PiLp.inner_apply, Fin.sum_univ_two, pair_zero, pair_one, RCLike.inner_apply]
  ring

/-- The actual physical normalization of a distributional gradient. -/
def normalizedWeakGradient (gx gy : Plane → ℂ) (z : ℍ) : GradientPair :=
  pair (z.im • gx (planeCoordinates z)) (z.im • gy (planeCoordinates z))

theorem norm_normalizedWeakGradient_sq (gx gy : Plane → ℂ) (z : ℍ) :
    ‖normalizedWeakGradient gx gy z‖ ^ 2 =
      z.im ^ 2 * (‖gx (planeCoordinates z)‖ ^ 2 + ‖gy (planeCoordinates z)‖ ^ 2) := by
  simp only [normalizedWeakGradient, norm_pair_sq, norm_smul, Real.norm_eq_abs, abs_of_pos z.im_pos]
  ring

/-- The derivative of an actual Möbius deck motion, with the height factors
in the genuine normalized cotangent representation. -/
def deckCotangent (A : SL(2, ℝ)) (z : ℍ) : GradientPair →ₗᵢ[ℂ] GradientPair := by
  let d := fderiv ℝ (moebiusPlane A) (planeCoordinates z)
  let r : ℝ := z.im / (A • z).im
  let F (p : GradientPair) :=
    pair (r • coordinateCotangent (p 0) (p 1) (d (1, 0)))
      (r • coordinateCotangent (p 0) (p 1) (d (0, 1)))
  refine { toFun := F, map_add' := ?_, map_smul' := ?_, norm_map' := ?_ }
  · intro p q
    ext j
    fin_cases j <;> simp [F, pair, PiLp.add_apply, coordinateCotangent_apply, smul_add] <;> ring
  · intro c p
    ext j
    fin_cases j <;> simp [F, pair, PiLp.smul_apply, coordinateCotangent_apply, Complex.real_smul] <;> ring
  · intro p
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    have h := actual_moebius_cotangent_energy A (coordinateCotangent (p 0) (p 1)) z
    change z.im ^ 2 * (‖coordinateCotangent (p 0) (p 1) (d (1, 0))‖ ^ 2 +
      ‖coordinateCotangent (p 0) (p 1) (d (0, 1))‖ ^ 2) = _ at h
    simp only [coordinateCotangent_apply, one_smul, zero_smul, add_zero, zero_add] at h
    have hr : 0 < r := div_pos z.im_pos (A • z).im_pos
    change ‖pair (r • coordinateCotangent (p 0) (p 1) (d (1, 0)))
      (r • coordinateCotangent (p 0) (p 1) (d (0, 1)))‖ ^ 2 = ‖p‖ ^ 2
    rw [norm_pair_sq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
      norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    simp only [coordinateCotangent_apply, mul_pow]
    rw [show r ^ 2 = z.im ^ 2 / (A • z).im ^ 2 from div_pow _ _ _]
    calc
      _ = (z.im ^ 2 * (‖(d (1, 0)).1 • p 0 + (d (1, 0)).2 • p 1‖ ^ 2 +
          ‖(d (0, 1)).1 • p 0 + (d (0, 1)).2 • p 1‖ ^ 2)) / (A • z).im ^ 2 := by
        ring
      _ = _ := by rw [h, mul_div_cancel_left₀ _ (pow_ne_zero _ (A • z).im_ne_zero)]

theorem deckCotangent_normalizedWeakGradient (A : SL(2, ℝ)) (gx gy : Plane → ℂ) (z : ℍ) :
    deckCotangent A z (normalizedWeakGradient gx gy (A • z)) =
      normalizedWeakGradient (moebiusWeakGradientX A⁻¹ gx gy) (moebiusWeakGradientY A⁻¹ gx gy) z := by
  unfold normalizedWeakGradient
  rw [show planeCoordinates (A • z) = moebiusPlane A (planeCoordinates z) from
    (moebiusPlane_actual A z).symm]
  ext j
  fin_cases j <;>
    simp only [deckCotangent, LinearIsometry.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, pair_zero,
      pair_one, moebiusWeakGradientX, moebiusWeakGradientY, inv_inv, coordinateCotangent_apply, Complex.real_smul] <;>
    push_cast <;> field_simp [(A • z).im_ne_zero]

variable (Γ : Subgroup SL(2, ℝ))

/-- Weak covariance for the actual complete quotient lift. -/
theorem original_weak_gradient_deck {u : ActualPDE.Surface Γ → ℂ} {gx gy : Plane → ℂ}
    (h : IsWeakGradient Γ u gx gy) (γ : Γ) : ∀ᵐ z : ℍ ∂volume,
      deckCotangent (γ : SL(2, ℝ)) z (normalizedWeakGradient gx gy (γ • z)) =
        normalizedWeakGradient gx gy z := by
  let A : SL(2, ℝ) := γ
  have hO : IsOpen upperPlane := isOpen_lt continuous_const continuous_snd
  have hSet : framedOpenSet A⁻¹ upperPlane = upperPlane := by
    rw [framedOpenSet, inter_eq_left]
    intro p hp
    exact moebiusPlane_maps_upper _ hp
  have h' := actual_moebius_weakGradient_transport A⁻¹ hO (subset_refl upperPlane)
    (planeLift Γ u) gx gy h
  rw [hSet, inv_inv] at h'
  have hLift : EqOn (planeLift Γ u ∘ moebiusPlane A) (planeLift Γ u) upperPlane := by
    intro p hp
    let z := pointAtPlane p
    rw [← pointAtPlane_of_upper hp]
    change planeLift Γ u (moebiusPlane A (planeCoordinates z)) = planeLift Γ u (planeCoordinates z)
    rw [show moebiusPlane A (planeCoordinates z) = planeCoordinates (A • z) from
      moebiusPlane_actual A z]
    change ActualPDE.zeroExtendedLift Γ u ((γ • z : ℍ) : ℂ) =
      ActualPDE.zeroExtendedLift Γ u (z : ℂ)
    rw [zeroExtendedLift_coe, zeroExtendedLift_coe, OrbitSurface.projection_smul]
  have hc := weakGradientOn_congr_function hO.measurableSet hLift h'
  filter_upwards [actual_weak_gradient_unique_upstairs Γ hc h] with z hz
  rw [show (γ • z : ℍ) = A • z from rfl, deckCotangent_normalizedWeakGradient]
  change pair (z.im • moebiusWeakGradientX A⁻¹ gx gy (z.re, z.im))
    (z.im • moebiusWeakGradientY A⁻¹ gx gy (z.re, z.im)) = _
  rw [hz.1, hz.2]
  rfl

end WP.V5.Spectral.OriginalWeakForm
