import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.LiteralPinchingMarkedFrame
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.StablePinchingFermiBridge

/-! The entire positive complete cyclic model, including both sides of
the actual waist, has the same marked angular period in the stable frame. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Spectral.SchulzeExact

open WP.V5.Stage1.FermiCollar

def literalPositivePinchingFermiFrame (s : ℝ) (hs : 0 < s) : SL(2, ℝ) :=
  literalPinchingWorldFrame s * pinchingFermiAffineFrame (2*Real.sinh (s/2))
    (mul_pos (by norm_num) (Real.sinh_pos_iff.mpr (by positivity)))

/-- The positive side matches the stable retained chart. The same frame
at positive waist supplies the second, outward side of the complete model. -/
def literalPositivePinchingPoint (s : ℝ) (hs : 0 < s) (a t : ℝ) : ℍ :=
  literalPositivePinchingFermiFrame s hs • fermiPoint (Real.arsinh (a/s)) (s*t)

theorem literal_positive_pinching_point_eq_stable (s : ℝ) (hs : 0 < s) (a t : ℝ) (ha : 0 < a) :
    literalPositivePinchingPoint s hs a t = literalPinchingWorldPoint s a t hs.le ha := by
  unfold literalPositivePinchingPoint literalPositivePinchingFermiFrame literalPinchingWorldPoint
  rw [mul_smul,stable_pinching_area_point_eq_fermi _ _ _ hs ha]

private theorem pinching_affine_fermi_deck_turn (s : ℝ) (hs : 0 < s) (r t : ℝ) :
    let c := 2*Real.sinh (s/2)
    let hc : 0 < c := mul_pos (by norm_num) (Real.sinh_pos_iff.mpr (by positivity))
    let A := pinchingFermiAffineFrame c hc
    pinchingUpperTriangularDeck (Real.exp (s/2)) (Real.exp_ne_zero _) •
      (A • fermiPoint r (s*t)) = A • fermiPoint r (s*(t+1)) := by
  dsimp only
  let c := 2*Real.sinh (s/2)
  let hc := (mul_pos (by norm_num : 0 < (2 : ℝ)) (Real.sinh_pos_iff.mpr (by positivity : 0 < s/2)))
  have hExp : Real.exp (s/2)^2 = Real.exp s := by rw [← Real.exp_nat_mul]; congr 1; ring
  have hScale : Real.exp s-1 = Real.exp (s/2)*c := by
    dsimp only [c]
    rw [Real.sinh_eq]
    have h₁ : Real.exp (s/2)*Real.exp (s/2) = Real.exp s := by simpa only [pow_two] using hExp
    have h₂ : Real.exp (s/2)*Real.exp (-(s/2)) = 1 := by
      rw [← Real.exp_add,add_neg_cancel,Real.exp_zero]
    linear_combination -h₁ + h₂
  have hPoint : ((fermiPoint r (s*(t+1)) : ℍ) : ℂ) =
      (Real.exp s : ℂ) * (fermiPoint r (s*t) : ℂ) := by
    have hE : Real.exp (s*(t+1)) = Real.exp s * Real.exp (s*t) := by
      rw [show s*(t+1)=s+s*t by ring,Real.exp_add]
    apply Complex.ext
    · simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
      change Real.exp (s*(t+1))*Real.sinh r/Real.cosh r =
        Real.exp s*(Real.exp (s*t)*Real.sinh r/Real.cosh r)
      rw [hE]
      ring
    · simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
      change Real.exp (s*(t+1))/Real.cosh r = Real.exp s*(Real.exp (s*t)/Real.cosh r)
      rw [hE,mul_div_assoc]
  apply UpperHalfPlane.ext
  rw [pinching_upper_triangular_deck_action,pinching_fermi_affine_frame_action c hc,
    pinching_fermi_affine_frame_action c hc,hPoint,← Complex.ofReal_pow,hExp]
  have hSC : (Real.exp s : ℂ)-1 = (Real.exp (s/2) : ℂ)*(c : ℂ) := by exact_mod_cast hScale
  have hC : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  apply (eq_div_iff hC).mpr
  rw [add_mul,mul_assoc,div_mul_cancel₀ _ hC]
  linear_combination -hSC

theorem literal_positive_pinching_deck_turn (s : ℝ) (hs : 0 < s) (a t : ℝ) :
    (literalPinchingMarkedWord s)⁻¹ • literalPositivePinchingPoint s hs a t =
      literalPositivePinchingPoint s hs a (t+1) := by
  unfold literalPositivePinchingPoint literalPositivePinchingFermiFrame
  rw [mul_smul,mul_smul,← WP.Geometry.HyperbolicModel.Axial.neg_smul (literalPinchingMarkedWord s)⁻¹,
    ← mul_smul,
    literal_pinching_world_frame_conjugacy,mul_smul,pinching_affine_fermi_deck_turn s hs]

/-- The whole periodization uses the literal inverse primitive generator
of the source group and increases the marked coordinate by every integer. -/
theorem literal_positive_pinching_deck_zpow (s : ℝ) (hs : 0 < s) (a t : ℝ) (n : ℤ) :
    ((literalPinchingMarkedWord s)⁻¹)^n • literalPositivePinchingPoint s hs a t =
      literalPositivePinchingPoint s hs a (t+n) := by
  let g := (literalPinchingMarkedWord s)⁻¹
  let p := literalPositivePinchingPoint s hs a
  have hStep (x : ℝ) : g • p x = p (x+1) := literal_positive_pinching_deck_turn s hs a x
  change g^n • p t = p (t+n)
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [add_comm (n : ℤ) 1,zpow_one_add,mul_smul,ih,hStep]
    congr 1
    push_cast
    ring
  | pred n ih =>
    apply (isometry_smul ℍ g).injective
    change g • (g ^ (-(n : ℤ)-1) • p t) = g • p (t+((-(n : ℤ)-1 : ℤ) : ℝ))
    rw [← mul_smul,← zpow_one_add,show 1+(-(n : ℤ)-1)=-(n : ℤ) by omega,ih,hStep]
    congr 1
    push_cast
    ring

theorem injective_literal_positive_pinching_point_angle (s : ℝ) (hs : 0 < s) (a : ℝ) :
    Function.Injective (literalPositivePinchingPoint s hs a) := by
  intro t u h
  have h₁ := (isometry_smul ℍ (literalPositivePinchingFermiFrame s hs)).injective h
  have h₂ := congrArg (fun x => (fermiCoordinates x).2) h₁
  change (fermiCoordinates (fermiPoint (Real.arsinh (a/s)) (s*t))).2 =
    (fermiCoordinates (fermiPoint (Real.arsinh (a/s)) (s*u))).2 at h₂
  rw [fermiCoordinates_point,fermiCoordinates_point] at h₂
  exact mul_left_cancel₀ hs.ne' h₂

end WP.V5.Spectral.SchulzeExact
