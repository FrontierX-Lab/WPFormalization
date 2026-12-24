import Papers.WP.Proof.Analysis.Painleve.CCH.CardanoRadicals
import Mathlib.RingTheory.RootsOfUnity.Complex

/-! Actual Cardano cube roots, without a root-selection hypothesis. -/
noncomputable section
namespace WP.Analysis.PainleveCardano
open Complex PainleveNativeElliptic

def cardanoZ (s : ℂ) : ℂ := exp (log (cardanoQ s) / 3)
def cardanoOmega : ℂ := exp (2 * Real.pi * I / 3)
def cardanoW (k : Fin 3) (s : ℂ) : ℂ := cardanoOmega ^ k.val * cardanoZ s
def cardanoRoot (k : Fin 3) (s : ℂ) : ℂ := -1 + cardanoW k s + (cardanoW k s)⁻¹

lemma cardanoZ_ne_zero (s : ℂ) : cardanoZ s ≠ 0 := exp_ne_zero _
lemma cardanoOmega_cube : cardanoOmega ^ 3 = 1 :=
  (Complex.isPrimitiveRoot_exp 3 (by norm_num)).pow_eq_one

lemma cardanoOmega_ne_zero : cardanoOmega ≠ 0 := exp_ne_zero _

lemma cardanoZ_cube {s : ℂ} (hs : s ∈ upperParameterDomain) :
    cardanoZ s ^ 3 = cardanoQ s := by
  rw [cardanoZ, ← exp_nat_mul]
  convert exp_log (cardanoQ_ne_zero hs) using 1
  congr 1
  ring

lemma cardanoZ_norm_gt_one {s : ℂ} (hs : s ∈ upperParameterDomain) :
    1 < ‖cardanoZ s‖ := by
  have hh := congrArg norm (cardanoZ_cube hs)
  rw [norm_pow] at hh
  have hq := cardanoQ_norm_gt_one hs
  have hn := norm_nonneg (cardanoZ s)
  by_contra! h
  have h2 : ‖cardanoZ s‖ ^ 2 ≤ 1 := by nlinarith
  have h3 : ‖cardanoZ s‖ ^ 3 ≤ 1 := by
    calc
      _ = ‖cardanoZ s‖ ^ 2 * ‖cardanoZ s‖ := by ring
      _ ≤ 1 * 1 := mul_le_mul h2 h (by positivity) (by norm_num)
      _ = 1 := by norm_num
  linarith

lemma cardanoW_ne_zero (k : Fin 3) (s : ℂ) : cardanoW k s ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ cardanoOmega_ne_zero) (cardanoZ_ne_zero s)

lemma cardanoW_cube (k : Fin 3) {s : ℂ} (hs : s ∈ upperParameterDomain) :
    cardanoW k s ^ 3 = cardanoQ s := by
  rw [cardanoW, mul_pow, ← pow_mul, Nat.mul_comm k.val, pow_mul,
    cardanoOmega_cube, one_pow, one_mul, cardanoZ_cube hs]

lemma cardanoRoot_equation (k : Fin 3) {s : ℂ} (hs : s ∈ upperParameterDomain) :
    nativeCubic (cardanoRoot k s) s = 0 := by
  have h := cardanoQ_add_inv hs
  rw [← cardanoW_cube k hs] at h
  have hn := cardanoW_ne_zero k s
  dsimp only [cardanoA] at h
  dsimp only [cardanoRoot, nativeCubic]
  field_simp [hn] at h ⊢
  linear_combination h

lemma cardanoZ_analytic : AnalyticOnNhd ℂ cardanoZ upperParameterDomain := by
  intro s hs
  have hq := cardanoQ_analytic s hs
  have hl : cardanoQ s ∈ slitPlane := Or.inr (cardanoQ_im hs).ne
  have ha : AnalyticAt ℂ (fun w ↦ log (cardanoQ w) / 3) s :=
    (hq.clog hl).div_const
  exact ha.cexp

lemma cardanoW_analytic (k : Fin 3) :
    AnalyticOnNhd ℂ (cardanoW k) upperParameterDomain := by
  intro s hs
  exact analyticAt_const.mul (cardanoZ_analytic s hs)

lemma cardanoRoot_analytic (k : Fin 3) :
    AnalyticOnNhd ℂ (cardanoRoot k) upperParameterDomain := by
  intro s hs
  have hw := cardanoW_analytic k s hs
  exact (analyticAt_const.add hw).add (hw.inv (cardanoW_ne_zero k s))

end WP.Analysis.PainleveCardano
