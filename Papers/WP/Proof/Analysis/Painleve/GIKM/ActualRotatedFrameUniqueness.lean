import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevGaugeRotation
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualCommonEntireRecessiveColumn

/-! A fixed connection between two entire frames is determined by their
limits along two tails of the same sector. -/

noncomputable section
set_option autoImplicit false

namespace WP.Analysis.PainleveKapaevActual

open Complex Set Filter Matrix
open PainleveVerticalActual PainleveSpectralActual PainleveSpectralParameter
open PainleveCommonColumnActual
open scoped Topology Matrix.Norms.Elementwise

private lemma phase_conjugation_entry (w : ℂ) (C : Mat2) (i j : Fin 2) :
    (phaseDiagonal w * C * phaseDiagonal (-w)) i j =
      exp ((if i = 0 then w else -w) - (if j = 0 then w else -w)) * C i j := by
  fin_cases i <;> fin_cases j <;>
    simp [phaseDiagonal, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  · calc
      _ = (exp w * exp (-w)) * C 0 0 := by ring
      _ = _ := by rw [← exp_add]; simp
  · rw [exp_add]
    ring
  · rw [sub_eq_add_neg, exp_add]
    ring
  · calc
      _ = (exp (-w) * exp w) * C 1 1 := by ring
      _ = _ := by rw [← exp_add]; simp

/-- The two opposite signs of the real phase exclude both off-diagonal
entries of the same constant matrix. -/
theorem phase_conjugation_eq_one_of_opposite_tails (C : Mat2) {p n : ℝ → ℂ}
    (hp : Tendsto (fun r => (p r).re) atTop atTop)
    (hn : Tendsto (fun r => -(n r).re) atTop atTop)
    (hP : Tendsto (fun r => phaseDiagonal (p r) * C * phaseDiagonal (-p r)) atTop (𝓝 1))
    (hN : Tendsto (fun r => phaseDiagonal (n r) * C * phaseDiagonal (-n r)) atTop (𝓝 1)) :
    C = 1 := by
  have hentry (w : ℝ → ℂ)
      (h : Tendsto (fun r => phaseDiagonal (w r) * C * phaseDiagonal (-w r)) atTop (𝓝 1))
      (i j : Fin 2) :
      Tendsto (fun r => exp ((if i = 0 then w r else -w r) -
        (if j = 0 then w r else -w r)) * C i j) atTop (𝓝 ((1 : Mat2) i j)) := by
    have he := ((continuous_apply j).tendsto _).comp (((continuous_apply i).tendsto _).comp h)
    change Tendsto (fun r => (phaseDiagonal (w r) * C * phaseDiagonal (-w r)) i j)
      atTop (𝓝 ((1 : Mat2) i j)) at he
    simpa only [phase_conjugation_entry] using he
  have hdiag (i : Fin 2) : C i i = 1 := by
    have hd : Tendsto (fun _ : ℝ => C i i) atTop (𝓝 (1 : ℂ)) := by
      simpa using hentry p hP i i
    exact tendsto_nhds_unique tendsto_const_nhds hd
  have hzero (w : ℝ → ℂ) (hw : Tendsto (fun r => (w r).re) atTop atTop) (c : ℂ)
      (h : Tendsto (fun r => exp (2 * w r) * c) atTop (𝓝 0)) : c = 0 := by
    have hs := (exp_negative_double_tendsto hw).mul h
    have he : (fun r => exp (-2 * w r) * (exp (2 * w r) * c)) = fun _ : ℝ => c := by
      funext r
      rw [← mul_assoc, ← exp_add]
      simp
    change Tendsto (fun r => exp (-2 * w r) * (exp (2 * w r) * c)) atTop (𝓝 (0 * 0)) at hs
    rw [he, mul_zero] at hs
    exact tendsto_nhds_unique tendsto_const_nhds hs
  have h01 : C 0 1 = 0 := by
    apply hzero p hp
    simpa [sub_neg_eq_add, ← two_mul] using hentry p hP 0 1
  have h10 : C 1 0 = 0 := by
    apply hzero (fun r => -n r) (by simpa using hn)
    simpa [sub_eq_add_neg, ← two_mul] using hentry n hN 1 0
  ext i j
  fin_cases i <;> fin_cases j
  · simpa using hdiag 0
  · simpa using h01
  · simpa using h10
  · simpa using hdiag 1

private lemma mat2Adj_continuous : Continuous (Matrix.adjugate : Mat2 → Mat2) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  change Continuous (fun F : Mat2 => Matrix.adjugate F i j)
  simp only [Matrix.adjugate_fin_two]
  have hc (i j : Fin 2) : Continuous (fun F : Mat2 => F i j) :=
    (continuous_apply j).comp (continuous_apply i)
  fin_cases i <;> fin_cases j
  · change Continuous (fun F : Mat2 => F 1 1)
    exact hc 1 1
  · change Continuous (fun F : Mat2 => -F 0 1)
    exact (hc 0 1).neg
  · change Continuous (fun F : Mat2 => -F 1 0)
    exact (hc 1 0).neg
  · change Continuous (fun F : Mat2 => F 0 0)
    exact hc 0 0

/-- Two normalized tails with identity limits give an identity limit for
their exact connection in the exponential gauge. -/
theorem tendsto_phase_conjugation_of_normalized_frames (C : Mat2) {w : ℝ → ℂ}
    {N N' : ℝ → Mat2} (hN : Tendsto N atTop (𝓝 1)) (hN' : Tendsto N' atTop (𝓝 1))
    (hdet : ∀ᶠ r in atTop, (N r).det = 1)
    (hC : ∀ᶠ r in atTop, N' r = N r * (phaseDiagonal (w r) * C * phaseDiagonal (-w r))) :
    Tendsto (fun r => phaseDiagonal (w r) * C * phaseDiagonal (-w r)) atTop (𝓝 1) := by
  have h := ((mat2Adj_continuous.tendsto (1 : Mat2)).comp hN).mul hN'
  rw [Matrix.adjugate_one, one_mul] at h
  apply h.congr'
  filter_upwards [hdet, hC] with r hd hr
  rw [Function.comp_apply, hr, ← mul_assoc, Matrix.adjugate_mul, hd, one_smul, one_mul]

end WP.Analysis.PainleveKapaevActual
