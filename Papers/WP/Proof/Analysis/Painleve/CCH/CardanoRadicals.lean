import Papers.WP.Proof.Analysis.Painleve.CCH.NativeWeierstrassFamily
import Mathlib.Analysis.Complex.SqrtDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-! The two-factor Cardano radical for the actual native cubic. -/
noncomputable section
namespace WP.Analysis.PainleveCardano
open Complex

def upperParameterDomain : Set ℂ := {s | 0 < s.im}
def cardanoA (s : ℂ) : ℂ := -1 - 3 * s / 2
def cardanoD (s : ℂ) : ℂ := sqrt (cardanoA s - 1) * sqrt (cardanoA s + 1)
def cardanoQ (s : ℂ) : ℂ := cardanoA s + cardanoD s

lemma cardanoA_im {s : ℂ} (hs : s ∈ upperParameterDomain) :
    (cardanoA s).im < 0 := by
  change 0 < s.im at hs
  norm_num [cardanoA, mul_im]
  linarith

lemma sqrt_sq (w : ℂ) : sqrt w ^ 2 = w :=
  Complex.cpow_nat_inv_pow w (by norm_num : (2 : ℕ) ≠ 0)

lemma sqrt_lower_quadrant {w : ℂ} (hw : w.im < 0) :
    0 < (sqrt w).re ∧ (sqrt w).im < 0 := by
  have hr : 0 ≤ (sqrt w).re := by
    change 0 ≤ (w ^ (2⁻¹ : ℂ)).re
    rw [Complex.cpow_inv_two_re]
    positivity
  have hi : (sqrt w).im ≤ 0 := by
    change (w ^ (2⁻¹ : ℂ)).im ≤ 0
    rw [Complex.cpow_inv_two_im_eq_neg_sqrt hw]
    exact neg_nonpos.mpr (Real.sqrt_nonneg _)
  have hh := congrArg Complex.im (sqrt_sq w)
  simp only [pow_two, mul_im] at hh
  constructor <;> nlinarith

lemma cardanoD_sq (s : ℂ) : cardanoD s ^ 2 = cardanoA s ^ 2 - 1 := by
  rw [cardanoD, mul_pow, sqrt_sq, sqrt_sq]
  ring

lemma cardanoD_im {s : ℂ} (hs : s ∈ upperParameterDomain) :
    (cardanoD s).im < 0 := by
  have ha := cardanoA_im hs
  have hm : (cardanoA s - 1).im < 0 := by simpa using ha
  have hp : (cardanoA s + 1).im < 0 := by simpa using ha
  obtain ⟨hrm, him⟩ := sqrt_lower_quadrant hm
  obtain ⟨hrp, hip⟩ := sqrt_lower_quadrant hp
  change (sqrt (cardanoA s - 1) * sqrt (cardanoA s + 1)).im < 0
  rw [mul_im]
  exact add_neg (mul_neg_of_pos_of_neg hrm hip) (mul_neg_of_neg_of_pos him hrp)

lemma cardanoQ_im {s : ℂ} (hs : s ∈ upperParameterDomain) :
    (cardanoQ s).im < 0 := by
  exact add_neg (cardanoA_im hs) (cardanoD_im hs)

lemma cardanoQ_ne_zero {s : ℂ} (hs : s ∈ upperParameterDomain) : cardanoQ s ≠ 0 := by
  intro h
  have := cardanoQ_im hs
  simp [h] at this

lemma cardano_unit_product (s : ℂ) :
    cardanoQ s * (cardanoA s - cardanoD s) = 1 := by
  have hd := cardanoD_sq s
  dsimp only [cardanoQ]
  linear_combination -hd

lemma cardanoQ_inv {s : ℂ} (hs : s ∈ upperParameterDomain) :
    (cardanoQ s)⁻¹ = cardanoA s - cardanoD s := by
  apply mul_left_cancel₀ (cardanoQ_ne_zero hs)
  rw [mul_inv_cancel₀ (cardanoQ_ne_zero hs), cardano_unit_product]

lemma cardanoQ_add_inv {s : ℂ} (hs : s ∈ upperParameterDomain) :
    cardanoQ s + (cardanoQ s)⁻¹ = 2 * cardanoA s := by
  rw [cardanoQ_inv hs, cardanoQ]
  ring

lemma cardanoQ_norm_gt_one {s : ℂ} (hs : s ∈ upperParameterDomain) :
    1 < ‖cardanoQ s‖ := by
  have hq := cardanoQ_im hs
  have ha := cardanoA_im hs
  have hn : 0 < normSq (cardanoQ s) := Complex.normSq_pos.mpr (cardanoQ_ne_zero hs)
  have he := congrArg Complex.im (cardanoQ_add_inv hs)
  norm_num [add_im, inv_im, mul_im] at he
  have he' : (cardanoQ s).im * normSq (cardanoQ s) - (cardanoQ s).im =
      2 * (cardanoA s).im * normSq (cardanoQ s) := by
    have := (div_eq_iff hn.ne').mp (show
      -(cardanoQ s).im / normSq (cardanoQ s) =
        2 * (cardanoA s).im - (cardanoQ s).im by linarith [he])
    nlinarith [this]
  apply Complex.one_lt_normSq_iff.mp
  nlinarith [mul_neg_of_neg_of_pos ha hn]

lemma cardanoA_analytic : AnalyticOnNhd ℂ cardanoA upperParameterDomain := by
  intro s _
  unfold cardanoA
  fun_prop

lemma cardanoD_analytic : AnalyticOnNhd ℂ cardanoD upperParameterDomain := by
  intro s hs
  have ha := cardanoA_analytic s hs
  have hm : cardanoA s - 1 ∈ slitPlane := Or.inr (by
    simpa using (cardanoA_im hs).ne)
  have hp : cardanoA s + 1 ∈ slitPlane := Or.inr (by
    simpa using (cardanoA_im hs).ne)
  have hm' : AnalyticAt ℂ sqrt (cardanoA s - 1) :=
    (Complex.differentiableOn_sqrt.analyticOnNhd isOpen_slitPlane) _ hm
  have hp' : AnalyticAt ℂ sqrt (cardanoA s + 1) :=
    (Complex.differentiableOn_sqrt.analyticOnNhd isOpen_slitPlane) _ hp
  have am : AnalyticAt ℂ (fun w ↦ cardanoA w - 1) s := ha.sub analyticAt_const
  have ap : AnalyticAt ℂ (fun w ↦ cardanoA w + 1) s := ha.add analyticAt_const
  exact (hm'.comp (f := fun w : ℂ ↦ cardanoA w - 1) am).mul
    (hp'.comp (f := fun w : ℂ ↦ cardanoA w + 1) ap)

lemma cardanoQ_analytic : AnalyticOnNhd ℂ cardanoQ upperParameterDomain := by
  intro s hs
  exact (cardanoA_analytic s hs).add (cardanoD_analytic s hs)

end WP.Analysis.PainleveCardano
