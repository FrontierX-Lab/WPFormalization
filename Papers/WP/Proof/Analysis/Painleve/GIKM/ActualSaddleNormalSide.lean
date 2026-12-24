import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualSaddleModelNormalTraces
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualSaddleModelBoundaryJump
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! The signs of the actual saddle normal offsets agree with the true saddle sides. -/

noncomputable section
set_option autoImplicit false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex Filter Set
open scoped Topology

private lemma saddleContourDeriv_im_lt_zero {a : ℝ} (ha : 0 < a) (q : ℝ) :
    (saddleContourDeriv a q).im < 0 := by
  have hDeriv := Complex.imCLM.hasFDerivAt.comp_hasDerivAt q (saddleContour_hasDerivAt a q)
  have hEq := hDeriv.unique (saddleContour_im_hasDerivAt a q)
  change (saddleContourDeriv a q).im = _ at hEq
  rw [hEq]
  exact mul_neg_of_neg_of_pos (by linarith only [ha])
    (by linarith only [saddleP_ge_one q, saddlePDeriv_mul_nonneg q])

/-- Near the original contour, positive and negative normal offsets
lie on the corresponding true sides of the same downward curve. -/
theorem eventually_saddleNormalPoint_sides {a : ℝ} (ha : 0 < a) (q : ℝ) :
    (∀ᶠ ε in 𝓝[>] (0 : ℝ), saddleNormalPoint a q ε ∈ saddlePlusSide a) ∧
    (∀ᶠ ε in 𝓝[<] (0 : ℝ), saddleNormalPoint a q ε ∈ saddleMinusSide a) := by
  let F : ℝ → ℝ := fun t => -(saddleContour a t).im
  have hMono : StrictMono F := fun x y hxy => neg_lt_neg (saddleContour_im_strictAnti ha hxy)
  have hSurj : Function.Surjective F := by
    intro r
    obtain ⟨t, ht⟩ := saddleContour_height_surjective ha (-r)
    change (saddleContour a t).im = -r at ht
    exact ⟨t, by dsimp only [F]; rw [ht, neg_neg]⟩
  let E : ℝ ≃o ℝ := hMono.orderIsoOfSurjective F hSurj
  let d := saddleContourDeriv a q
  let Z (ε : ℝ) := saddleNormalPoint a q ε
  let X (ε : ℝ) := E.symm (-(Z ε).im)
  let gap (ε : ℝ) := (Z ε).re - (saddleContour a (X ε)).re
  have hImag (ε : ℝ) : (saddleContour a (X ε)).im = (Z ε).im := by
    have hE := E.apply_symm_apply (-(Z ε).im)
    change -(saddleContour a (X ε)).im = -(Z ε).im at hE
    linarith only [hE]
  have hZ0 : Z 0 = saddleContour a q := by
    simp only [Z, saddleNormalPoint, ofReal_zero, zero_mul, add_zero]
  have hX0 : X 0 = q :=
    (saddleContour_im_strictAnti ha).injective (by simpa only [hZ0] using hImag 0)
  have hG0 : gap 0 = 0 := by simp only [gap, hZ0, hX0, sub_self]
  have hD : 0 < -d.im := neg_pos.mpr (saddleContourDeriv_im_lt_zero ha q)
  have hF' : HasDerivAt F (-d.im) q := by
    exact (Complex.imCLM.hasFDerivAt.comp_hasDerivAt q (saddleContour_hasDerivAt a q)).neg
  have hInv : HasDerivAt (fun r => E.symm r) (-d.im)⁻¹ (F q) := by
    have hEq : E.symm (F q) = q := E.symm_apply_apply q
    have hDeriv : HasDerivAt F (-d.im) (E.symm (F q)) := by rw [hEq]; exact hF'
    exact hDeriv.of_local_left_inverse E.symm.continuous.continuousAt hD.ne'
      (.of_forall fun r => E.apply_symm_apply r)
  have hZR : HasDerivAt (fun ε => (Z ε).re) (-d.im) 0 := by
    have hEq (ε : ℝ) : (Z ε).re = (saddleContour a q).re + (-d.im) * ε := by
      unfold Z saddleNormalPoint d
      simp only [add_re, mul_assoc, mul_re, ofReal_re, ofReal_im, I_re, zero_mul,
        I_im, one_mul, zero_sub, sub_zero]
      ring
    simp_rw [hEq]
    simpa only [id_eq, mul_one] using
      ((hasDerivAt_id (0 : ℝ)).const_mul (-d.im)).const_add (saddleContour a q).re
  have hZI : HasDerivAt (fun ε => -(Z ε).im) (-d.re) 0 := by
    have hEq (ε : ℝ) : -(Z ε).im = -(saddleContour a q).im + (-d.re) * ε := by
      unfold Z saddleNormalPoint d
      simp only [add_im, mul_assoc, mul_im, ofReal_re, ofReal_im, I_re, zero_mul,
        I_im, one_mul, zero_add, add_zero]
      ring
    simp_rw [hEq]
    simpa only [id_eq, mul_one] using
      ((hasDerivAt_id (0 : ℝ)).const_mul (-d.re)).const_add (-(saddleContour a q).im)
  have hX : HasDerivAt X ((-d.im)⁻¹ * (-d.re)) 0 := by
    have hV : -(Z 0).im = F q := by rw [hZ0]
    rw [← hV] at hInv
    exact hInv.comp 0 hZI
  have hR : HasDerivAt (fun t => (saddleContour a t).re) d.re q :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt q (saddleContour_hasDerivAt a q)
  have hR0 : HasDerivAt (fun t => (saddleContour a t).re) d.re (X 0) :=
    hX0 ▸ hR
  let m := -d.im - d.re * ((-d.im)⁻¹ * (-d.re))
  have hGap : HasDerivAt gap m 0 := hZR.sub (hR0.comp 0 hX)
  have hm : 0 < m := by
    have hEq : m = -d.im + d.re ^ 2 / (-d.im) := by
      dsimp only [m]
      ring
    rw [hEq]
    exact add_pos_of_pos_of_nonneg hD (div_nonneg (sq_nonneg _) hD.le)
  have hRatio := hGap.tendsto_slope_zero.eventually (eventually_gt_nhds hm)
  have hQ (ε t : ℝ) (ht : (saddleContour a t).im = (Z ε).im) : t = X ε :=
    (saddleContour_im_strictAnti ha).injective (ht.trans (hImag ε).symm)
  constructor
  · have hS : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] (0 : ℝ) :=
      nhdsWithin_mono _ (fun ε hε => ne_of_gt hε)
    filter_upwards [hRatio.filter_mono hS, self_mem_nhdsWithin] with ε hε hpos
    have hp : 0 < ε := hpos
    rw [zero_add, hG0, sub_zero, smul_eq_mul] at hε
    have hSign : 0 < gap ε := pos_of_mul_pos_right hε (inv_nonneg.mpr hp.le)
    intro t ht
    rw [hQ ε t ht]
    exact sub_pos.mp hSign
  · have hS : 𝓝[<] (0 : ℝ) ≤ 𝓝[≠] (0 : ℝ) :=
      nhdsWithin_mono _ (fun ε hε => ne_of_lt hε)
    filter_upwards [hRatio.filter_mono hS, self_mem_nhdsWithin] with ε hε hneg
    have hn : ε < 0 := hneg
    rw [zero_add, hG0, sub_zero, smul_eq_mul] at hε
    have hSign : gap ε < 0 := neg_of_mul_pos_right hε (inv_nonpos.mpr hn.le)
    intro t ht
    rw [hQ ε t ht]
    exact sub_lt_zero.mp hSign

end WP.Analysis.PainleveKapaevSaddleActual
