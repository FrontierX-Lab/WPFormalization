import Papers.WP.Proof.Local.GenuineCutModuli.OriginalLiftedWallFarOrientation
import Papers.WP.Proof.Geometry.ParabolicCylinderCoordinates

/-! Oriented plane coordinates interpolating between cusp and cuff periods. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Function Topology Filter
open scoped UpperHalfPlane MatrixGroups unitInterval
namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Holonomy.Goldman.Periods

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN WP.V5.Local.MarkedReference
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicModel
open WP.Topology.FreePuncturedWinding
local notation "SL₂" => SL(2, ℝ)

def tilt (t : ℝ) : ℝ × ℝ ≃ₜ ℝ × ℝ where
  toFun z := (z.1 - t * z.2, z.2)
  invFun z := (z.1 + t * z.2, z.2)
  left_inv z := by simp
  right_inv z := by simp

def stretch (t : ℝ) : ℝ × ℝ ≃ₜ ℝ × ℝ where
  toFun z := (z.1 * Real.exp (-(t * z.2)), z.2)
  invFun z := (z.1 * Real.exp (t * z.2), z.2)
  left_inv z := by simp [mul_assoc, ← Real.exp_add]
  right_inv z := by simp [mul_assoc, ← Real.exp_add]

def rotateCoords (t : ℝ) : ℝ × ℝ ≃ₜ ℝ × ℝ :=
  (tilt t).trans ((Homeomorph.prodComm ℝ ℝ).trans ((tilt (-t)).trans
    ((Homeomorph.prodComm ℝ ℝ).trans (tilt t))))

def periodChart (t : ℝ) : ℍ ≃ₜ ℂ :=
  horizontalCoordinates.trans ((stretch t).trans ((rotateCoords (1 - t)).trans
    Complex.equivRealProdCLM.symm.toHomeomorph))

theorem period_formula (t : ℝ) (z : ℍ) :
    periodChart t z =
      let v := Real.log z.im
      let a := 1 - t
      let x := z.re * Real.exp (-(t * v)) - a * v
      let y := v - (-a) * x
      (⟨x - a * y,y⟩ : ℂ) := rfl

theorem continuous_periodChart : Continuous fun p : ℝ × ℍ => periodChart p.1 p.2 := by
  simp only [period_formula]
  apply Complex.equivRealProdCLM.toHomeomorph.isEmbedding.continuous_iff.mpr
  have hv : ∀ p : ℝ × ℍ, p.2.im ≠ 0 := fun _ => UpperHalfPlane.im_ne_zero _
  apply Continuous.prodMk
  · fun_prop (disch := exact hv)
  · fun_prop (disch := exact hv)

theorem period_zero (z : ℍ) :
    periodChart 0 z = ⟨-Real.log z.im, z.re⟩ := by
  rw [period_formula]
  apply Complex.ext <;> simp

theorem period_one (z : ℍ) :
    periodChart 1 z = ⟨z.re / z.im, Real.log z.im⟩ := by
  rw [period_formula]
  simp [Real.exp_neg, Real.exp_log z.im_pos, div_eq_mul_inv]

theorem period_translate (z : ℍ) :
    periodChart 0 ((1 : ℝ) +ᵥ z) = planeVerticalTranslation 1 (periodChart 0 z) := by
  rw [period_zero, period_zero]
  have h := horizontalCoordinates_vadd 1 z
  exact Complex.ext (congrArg (fun p : ℝ × ℝ => -p.2) h)
    ((congrArg Prod.fst h).trans (add_comm _ _))

theorem period_dilate (B : ℝ) (z : ℍ) :
    periodChart 1 ((⟨Real.exp B,Real.exp_pos B⟩ : {r : ℝ // 0 < r}) • z) =
      planeVerticalTranslation B (periodChart 1 z) := by
  rw [period_one, period_one, UpperHalfPlane.pos_real_re, UpperHalfPlane.pos_real_im]
  apply Complex.ext
  · change Real.exp B * z.re / (Real.exp B * z.im) = z.re / z.im
    exact mul_div_mul_left _ _ (Real.exp_pos B).ne'
  · change Real.log (Real.exp B * z.im) = Real.log z.im + B
    rw [Real.log_mul (Real.exp_pos _).ne' z.im_ne_zero, Real.log_exp, add_comm]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Holonomy.Goldman.Periods
