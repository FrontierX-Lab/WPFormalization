import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.LiteralPinchingSignedCyclicChart
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.CylinderOppositeSideDisplacement
import Papers.WP.Proof.Geometry.HyperbolicDisplacementCoordinates

/-! The marked stable chart uses the same actual signed area as the
physical collar defined by the original cyclic-axis coordinates. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open WP.Geometry.HyperbolicModel Axial Axial.Classification Axial.CyclicCoordinates
open WP.Geometry.HyperbolicCompactCore WP.V5.Stage1.FermiCollar
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Spectral.SchulzeExact

private theorem cosh_stable_pinching_period_displacement (s : ℝ) (hs : 0 < s) (a t : ℝ) :
    let x := literalPositivePinchingPoint s hs a t
    Real.cosh (dist x (literalPinchingMarkedWord s • x)) =
      Real.cosh s + (Real.cosh s - 1) * (a / s)^2 := by
  intro x
  let A := literalPinchingMarkedWord s
  let P := literalPositivePinchingFermiFrame s hs
  let r := Real.arsinh (a/s)
  have hInv : dist x (A • x) = dist x (A⁻¹ • x) := by
    calc
      _ = dist (A⁻¹ • x) (A⁻¹ • (A • x)) := ((isometry_smul ℍ A⁻¹).dist_eq _ _).symm
      _ = _ := by rw [inv_smul_smul,dist_comm]
  rw [hInv,show A⁻¹ • x = literalPositivePinchingPoint s hs a (t+1) from
    literal_positive_pinching_deck_turn s hs a t]
  change Real.cosh (dist (P • fermiPoint r (s*t))
    (P • fermiPoint r (s*(t+1)))) = _
  rw [(isometry_smul ℍ P).dist_eq,fermi_cosh_distance_of_coordinates,
    show s*t-s*(t+1) = -s by ring,Real.cosh_neg]
  have hSinh : Real.sinh r = a / s := Real.sinh_arsinh _
  have hIdentity := Real.cosh_sq_sub_sinh_sq r
  rw [hSinh] at hIdentity ⊢
  linear_combination (norm := ring) Real.cosh s * hIdentity

/-- The physical area magnitudes in the two actual primitive cyclic
charts agree. One original period displacement determines this equality
without reference to an arbitrary selected conjugator. -/
theorem original_positive_marked_stable_area_abs (s : ℝ) (hs : 0 < s)
    (hA : 2 < |Matrix.trace (literalPinchingMarkedWord s).val|)
    (hLen : translationLength (literalPinchingMarkedWord s) = s)
    (k : ℝ) (hk : |k| = s) (a t : ℝ) :
    let A := literalPinchingMarkedWord s
    let x := literalPositivePinchingPoint s hs a t
    |k * (coordinates A hA x).1| = |a| := by
  intro A x
  let v := (coordinates A hA x).1
  have hD := cosh_hyperbolic_displacement A hA x
  change Real.cosh (dist x (A • x)) = Real.cosh (translationLength A) +
    (Real.cosh (translationLength A) - 1) * v^2 at hD
  have hStable := cosh_stable_pinching_period_displacement s hs a t
  change Real.cosh (dist x (A • x)) = Real.cosh s + (Real.cosh s - 1) * (a / s)^2 at hStable
  have hLen' : translationLength A = s := hLen
  rw [hLen',hStable] at hD
  have hC : Real.cosh s - 1 ≠ 0 := sub_ne_zero.mpr (Real.one_lt_cosh.mpr hs.ne').ne'
  have hEq : v^2 = (a/s)^2 := mul_left_cancel₀ hC (by linarith only [hD])
  have hAbs : |v| = |a/s| := (sq_eq_sq₀ (abs_nonneg v) (abs_nonneg (a/s))).mp
    (by simpa only [sq_abs] using hEq)
  change |k * v| = _
  rw [abs_mul,hk,hAbs,abs_div,abs_of_pos hs,mul_div_cancel₀ _ hs.ne']

/-- The exact orientation produces the inward stable area coordinate
with the sign fixed by the original outside component. -/
theorem original_positive_marked_stable_area_signed (s : ℝ) (hs : 0 < s)
    (hA : 2 < |Matrix.trace (literalPinchingMarkedWord s).val|)
    (hLen : translationLength (literalPinchingMarkedWord s) = s)
    (k : ℝ) (hk : |k| = s) (a t : ℝ)
    (hSide : 0 < k * (coordinates (literalPinchingMarkedWord s) hA
      (literalPositivePinchingPoint s hs a t)).1 ↔ a < 0) :
    k * (coordinates (literalPinchingMarkedWord s) hA (literalPositivePinchingPoint s hs a t)).1 =
      -a := by
  let x := k * (coordinates (literalPinchingMarkedWord s) hA
    (literalPositivePinchingPoint s hs a t)).1
  have hAbs : |x| = |a| := original_positive_marked_stable_area_abs s hs hA hLen k hk a t
  change 0 < x ↔ a < 0 at hSide
  change x = -a
  by_cases ha : a < 0
  · rwa [abs_of_pos (hSide.mpr ha),abs_of_neg ha] at hAbs
  · have hx : x ≤ 0 := le_of_not_gt (fun h => ha (hSide.mp h))
    rw [abs_of_nonpos hx,abs_of_nonneg (le_of_not_gt ha)] at hAbs
    linarith only [hAbs]

/-- Any actual cutoff with the original collar's outward profile has
that exact profile in the signed stable cyclic cell. -/
theorem original_positive_marked_cutoff_stable_area {X : Type*} (s : ℝ) (hs : 0 < s)
    (hA : 2 < |Matrix.trace (literalPinchingMarkedWord s).val|)
    (hLen : translationLength (literalPinchingMarkedWord s) = s)
    (k : ℝ) (hk : |k| = s) (a t : ℝ) (U : Set ℍ)
    (q : ℍ → X) (χ : X → ℝ) (f : ℝ → ℝ)
    (hχ : ∀ x ∈ U, χ (q x) = f (k * (coordinates (literalPinchingMarkedWord s) hA x).1))
    (hx : literalPositivePinchingPoint s hs a t ∈ U)
    (hSide : 0 < k * (coordinates (literalPinchingMarkedWord s) hA
      (literalPositivePinchingPoint s hs a t)).1 ↔ a < 0) :
    χ (q (literalPositivePinchingPoint s hs a t)) = f (-a) := by
  rw [hχ _ hx,original_positive_marked_stable_area_signed s hs hA hLen k hk a t hSide]

end WP.V5.Spectral.SchulzeExact
