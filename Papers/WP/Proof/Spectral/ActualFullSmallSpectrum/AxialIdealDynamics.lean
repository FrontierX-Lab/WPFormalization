import Papers.WP.Proof.Geometry.IdealEndpointSLFrame
import Papers.WP.Proof.Geometry.KleinClosedDiskGroupAction
import Papers.WP.Proof.Geometry.HyperbolicClassification

/-! A genuine axial element has exactly its two actual line ends as fixed
points on the ideal circle. -/

noncomputable section
set_option autoImplicit false

open Set Metric
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.CoreCover

open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicDirichlet
open WP.Geometry.HyperbolicModel Axial Axial.Classification

private abbrev slGL : SL(2, ℝ) →* GL (Fin 2) ℝ := Matrix.SpecialLinearGroup.mapGL ℝ

theorem kleinAction_negSL (P : SL(2, ℝ)) (z : ℂ) :
    kleinAction (slGL (-P)) z = kleinAction (slGL P) z := by
  have hEntry (i j : Fin 2) : (slGL (-P)) i j = - (slGL P) i j := by
    change (algebraMap ℝ ℝ) ((-P).val i j) = -(algebraMap ℝ ℝ) (P.val i j)
    simp
  have hD : kleinActionDenom (slGL (-P)) z = kleinActionDenom (slGL P) z := by
    simp only [kleinActionDenom, hEntry, neg_sq, neg_mul_neg]
  have hN : kleinActionNumer (slGL (-P)) z = kleinActionNumer (slGL P) z := by
    apply Complex.ext <;> simp only [kleinActionNumer, hEntry, neg_sq, neg_mul_neg] <;> ring
  simp only [kleinAction, fractionalAffine, hD, hN]

private theorem kleinAction_diagonal_fixes_only_poles {L : ℝ} (hL : 0 < L)
    {z : ℂ} (hz : ‖z‖ = 1) (hFix : kleinAction (slGL (diagonal L)) z = z) :
    z = -Complex.I ∨ z = Complex.I := by
  let d := Real.exp (L / 2)
  let g := slGL (diagonal L)
  have hEntries (i j : Fin 2) : g i j = (diagonal L).val i j := by
    change (algebraMap ℝ ℝ) ((diagonal L).val i j) = _
    simp
  have hD : kleinActionDenom g z = d ^ 2 * (1 + z.im) + (d⁻¹) ^ 2 * (1 - z.im) := by
    simp [kleinActionDenom, hEntries, Axial.diagonal, Matrix.SpecialLinearGroup.diag2,
      Matrix.SpecialLinearGroup.diag2n, d, sub_eq_add_neg]
  have hN : (kleinActionNumer g z).im = d ^ 2 * (1 + z.im) - (d⁻¹) ^ 2 * (1 - z.im) := by
    simp [kleinActionNumer, hEntries, Axial.diagonal, Matrix.SpecialLinearGroup.diag2,
      Matrix.SpecialLinearGroup.diag2n, d, sub_eq_add_neg]
  have hPos : 0 < kleinActionDenom g z := kleinActionDenom_pos_closed g z hz.le
  have hIm := congrArg Complex.im hFix
  change (kleinAction g z).im = z.im at hIm
  simp only [kleinAction, fractionalAffine, Complex.smul_im, smul_eq_mul] at hIm
  have hRead : (kleinActionNumer g z).im = kleinActionDenom g z * z.im := by
    have h := hIm
    rw [← div_eq_inv_mul, div_eq_iff hPos.ne'] at h
    simpa only [mul_comm] using h
  rw [hD,hN] at hRead
  have hProd : (d ^ 2 - (d⁻¹) ^ 2) * (1 - z.im ^ 2) = 0 := by linear_combination hRead
  have hGreater : 1 < d := Real.one_lt_exp_iff.mpr (by linarith)
  have hInv : d⁻¹ < 1 := inv_lt_one_of_one_lt₀ hGreater
  have hInvPos : 0 < d⁻¹ := inv_pos.mpr (lt_trans zero_lt_one hGreater)
  have hDiff : d ^ 2 - (d⁻¹) ^ 2 ≠ 0 := sub_ne_zero.mpr (by
    have hh := (sq_lt_sq₀ hInvPos.le (zero_lt_one.trans hGreater).le).mpr (lt_trans hInv hGreater)
    exact hh.ne')
  have hSq := sub_eq_zero.mp ((mul_eq_zero.mp hProd).resolve_left hDiff)
  have hNormSq := congrArg (fun r : ℝ => r ^ 2) hz
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, one_pow] at hNormSq
  have hRe : z.re = 0 := sq_eq_zero_iff.mp (by linarith only [hSq, hNormSq])
  have hImF : (z.im-1) * (z.im+1) = 0 := by linear_combination -hSq
  rcases mul_eq_zero.mp hImF with h | h
  · exact Or.inr (Complex.ext (by simpa using hRe) (by simpa using sub_eq_zero.mp h))
  · exact Or.inl (Complex.ext (by simpa using hRe) (by simpa using eq_neg_of_add_eq_zero_left h))

/-- The ideal fixed points of a genuine axial SL element are endpoints of
its actual normalized axis. -/
theorem kleinAction_axial_fixes_only_ends (A : SL(2, ℝ))
    (hA : 2 < |Matrix.trace A.val|) {z : ℂ} (hz : ‖z‖ = 1)
    (hFix : kleinAction (slGL A) z = z) :
    z = kleinAction (slGL (conjugator A hA)) (-Complex.I) ∨
      z = kleinAction (slGL (conjugator A hA)) Complex.I := by
  let P := conjugator A hA
  let D := diagonal (traceLength A)
  let w := kleinAction (slGL P⁻¹) z
  have hzC : z ∈ closedBall (0 : ℂ) 1 := by simpa only [mem_closedBall, dist_zero_right] using hz.le
  have hw : ‖w‖ = 1 := (kleinAction_norm_one_iff _ hz.le).mpr hz
  have hwC : w ∈ closedBall (0 : ℂ) 1 := by simpa only [mem_closedBall, dist_zero_right] using hw.le
  have hBack : kleinAction (slGL P) w = z := by
    exact (by simpa only [w, slGL, map_inv, inv_inv] using
      kleinAction_inv_closedDisk ((slGL P)⁻¹) hzC)
  have hConj : kleinAction (slGL (P * D * P⁻¹)) z = z := by
    rcases conjugator_spec A hA with he | he
    · exact he ▸ hFix
    · rw [he, kleinAction_negSL] at hFix
      exact hFix
  rw [slKleinAction_mul_closed (P * D) P⁻¹ hzC, slKleinAction_mul_closed P D hwC] at hConj
  change kleinAction (slGL P) (kleinAction (slGL D) w) = z at hConj
  rw [← hBack] at hConj
  have hFixed := kleinAction_injOn_closedDisk (slGL P) (kleinAction_maps_closedDisk (slGL D) hwC) hwC hConj
  rcases kleinAction_diagonal_fixes_only_poles (traceLength_pos A hA) hw hFixed with he | he
  · exact Or.inl (hBack.symm.trans (congrArg (kleinAction (slGL P)) he))
  · exact Or.inr (hBack.symm.trans (congrArg (kleinAction (slGL P)) he))

end WP.V5.Local.CoreCover
