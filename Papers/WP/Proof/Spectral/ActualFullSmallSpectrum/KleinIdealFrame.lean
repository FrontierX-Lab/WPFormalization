import Papers.WP.Proof.Geometry.IdealEndpointSLFrame
import Papers.WP.Proof.Geometry.HyperbolicAxisEndpoints
import Papers.WP.Proof.Geometry.HyperbolicMoebiusBoundaryLimits
import Papers.WP.Proof.Geometry.KleinClosedDiskGroupAction
import Papers.WP.Proof.Local.CoreCover.KleinIdealHulls

/-! The concrete Cayley endpoint coordinates and the ideal Klein chords
use the same actual frame. -/

noncomputable section
set_option autoImplicit false

open Set Metric
open scoped UpperHalfPlane MatrixGroups unitInterval

namespace WP.V5.Local.CoreCover

open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicDirichlet
open WP.Geometry.HyperbolicBoundary WP.Geometry.HyperbolicModel.Axial

private abbrev slGL : SL(2, ℝ) →* GL (Fin 2) ℝ := Matrix.SpecialLinearGroup.mapGL ℝ

private theorem I_mul_ideal_fraction (a b : ℝ) :
    Complex.I * (((a : ℂ) - Complex.I * b) / ((a : ℂ) + Complex.I * b)) =
      idealColumn a b := by
  apply Complex.ext <;>
    simp only [Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im, Complex.normSq_apply,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re,
      Complex.sub_im, Complex.add_re, Complex.add_im, zero_mul, one_mul, mul_zero,
      add_zero, zero_add, sub_zero, zero_sub, idealColumn, pow_two] <;> ring

theorem I_mul_axisCurve_zero_eq_klein_ideal (P : SL(2, ℝ)) :
    Complex.I * axisCurve P 0 = kleinAction (slGL P) (-Complex.I) := by
  rw [axisCurve_zero_fraction, slKlein_neg_I_eq_idealColumn]
  exact I_mul_ideal_fraction _ _

theorem I_mul_axisCurve_one_eq_klein_ideal (P : SL(2, ℝ)) :
    Complex.I * axisCurve P 1 = kleinAction (slGL P) Complex.I := by
  rw [axisCurve_one_fraction, slKlein_I_eq_idealColumn]
  exact I_mul_ideal_fraction _ _

/-- In the chart that sends a prescribed chord to the vertical diameter,
opposite strict affine sides of that chord have opposite real coordinates. -/
theorem normalized_ideal_chord_re_product_neg
    (P : SL(2, ℝ)) (f : ℂ →ᴬ[ℝ] ℝ)
    (hA : f (kleinAction (slGL P) (-Complex.I)) = 0)
    (hB : f (kleinAction (slGL P) Complex.I) = 0)
    {u v : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hU : 0 < f u) (hV : f v < 0) :
    (kleinAction (slGL P⁻¹) u).re * (kleinAction (slGL P⁻¹) v).re < 0 := by
  let g := slGL P
  let A := f.contLinear (1 : ℂ)
  let B := f.contLinear Complex.I
  let C := f 0
  have hF (z : ℂ) : f z = A * z.re + B * z.im + C := by
    have he := f.toAffineMap.map_vadd (0 : ℂ) z
    change f (z + 0) = f.contLinear z + f 0 at he
    rw [add_zero] at he
    have hz : z = z.re • (1 : ℂ) + z.im • Complex.I := by
      simpa only [Complex.real_smul, mul_one] using (Complex.re_add_im z).symm
    calc
      f z = f.contLinear z + f 0 := he
      _ = f.contLinear (z.re • (1 : ℂ) + z.im • Complex.I) + f 0 :=
        congrArg (fun w => f.contLinear w + f 0) hz
      _ = A * z.re + B * z.im + C := by
        rw [map_add, map_smul, map_smul]
        change z.re * A + z.im * B + C = _
        ring
  let L (z : ℂ) := A * (kleinActionNumer g z).re + B * (kleinActionNumer g z).im + C * kleinActionDenom g z
  have hRead (z : ℂ) (hz : ‖z‖ ≤ 1) : L z = kleinActionDenom g z * f (kleinAction g z) := by
    rw [hF]
    have hD := (kleinActionDenom_pos_closed g z hz).ne'
    dsimp only [L, kleinAction, fractionalAffine]
    simp only [Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, add_zero]
    field_simp
  have hLin (z : ℂ) : L z = L 0 + (L 1 - L 0) * z.re + (L Complex.I - L 0) * z.im := by
    simp only [L, kleinActionNumer, kleinActionDenom, Complex.zero_re, Complex.zero_im,
      Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im]
    ring
  have hLI : L Complex.I = 0 := by rw [hRead _ (by simp), hB, mul_zero]
  have hLmI : L (-Complex.I) = 0 := by rw [hRead _ (by simp), hA, mul_zero]
  have hL0 : L 0 = 0 := by
    have h := hLin (-Complex.I)
    simp only [hLmI, hLI, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im, neg_zero] at h
    linarith only [h]
  have hLinear (z : ℂ) : L z = L 1 * z.re := by rw [hLin, hL0, hLI]; ring
  let u' := kleinAction (slGL P⁻¹) u
  let v' := kleinAction (slGL P⁻¹) v
  have huB : u ∈ closedBall (0 : ℂ) 1 := by simpa only [mem_closedBall, dist_zero_right] using hu.le
  have hvB : v ∈ closedBall (0 : ℂ) 1 := by simpa only [mem_closedBall, dist_zero_right] using hv.le
  have huN : ‖u'‖ ≤ 1 := by
    simpa only [mem_closedBall, dist_zero_right, u'] using
      kleinAction_maps_closedDisk (slGL P⁻¹) huB
  have hvN : ‖v'‖ ≤ 1 := by
    simpa only [mem_closedBall, dist_zero_right, v'] using
      kleinAction_maps_closedDisk (slGL P⁻¹) hvB
  have hBackU : kleinAction g u' = u := by
    simpa only [g, u', slGL, map_inv, inv_inv] using
      kleinAction_inv_closedDisk ((slGL P)⁻¹) huB
  have hBackV : kleinAction g v' = v := by
    simpa only [g, v', slGL, map_inv, inv_inv] using
      kleinAction_inv_closedDisk ((slGL P)⁻¹) hvB
  have hLU : 0 < L u' := by
    rw [hRead u' huN, hBackU]
    exact mul_pos (kleinActionDenom_pos_closed g u' huN) hU
  have hLV : L v' < 0 := by
    rw [hRead v' hvN, hBackV]
    exact mul_neg_of_pos_of_neg (kleinActionDenom_pos_closed g v' hvN) hV
  have hProduct := mul_neg_of_pos_of_neg hLU hLV
  rw [hLinear u', hLinear v'] at hProduct
  change u'.re * v'.re < 0
  by_contra! h
  have hn := mul_nonneg (sq_nonneg (L 1)) h
  exact (not_lt_of_ge (show 0 ≤ (L 1 * u'.re) * (L 1 * v'.re) by
    convert hn using 1 <;> ring)) hProduct

end WP.V5.Local.CoreCover
