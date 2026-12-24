module

public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Analysis.InnerProductSpace.Continuous
public import Mathlib.Basic.ENNReal.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

open LinearPMap
open scoped ComplexConjugate ENNReal Topology

namespace WP.V5.Spectral.OperatorFormCore

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- The diagonal quadratic form on the original operator domain. -/
def formQuadratic (A : E →ₗ.[ℂ] E) (v : A.domain) : ℝ := (inner ℂ (v : E) (A v)).re

/-- The real expression whose positive part is used in the original dual energy. -/
def formScore (A : E →ₗ.[ℂ] E) (u : E) (v : A.domain) : ℝ :=
  2 * (inner ℂ u (A v)).re - formQuadratic A v

private theorem form_real_symm (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A) (v w : A.domain) :
    (inner ℂ (v : E) (A w)).re = (inner ℂ (w : E) (A v)).re := by
  have hFormal := A.adjoint_isFormalAdjoint hA.dense_domain
  rw [LinearPMap.isSelfAdjoint_def.mp hA] at hFormal
  rw [← hFormal v w, ← inner_conj_symm (w : E) (A v), Complex.conj_re]

private theorem formQuadratic_add (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A) (v w : A.domain) :
    formQuadratic A (v + w) = formQuadratic A v + formQuadratic A w +
      2 * (inner ℂ (v : E) (A w)).re := by
  simp only [formQuadratic, Submodule.coe_add, LinearPMap.map_add, inner_add_left, inner_add_right, Complex.add_re]
  rw [form_real_symm A hA w v]
  ring

private theorem formQuadratic_sub (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A) (v w : A.domain) :
    formQuadratic A (v - w) = formQuadratic A v + formQuadratic A w -
      2 * (inner ℂ (v : E) (A w)).re := by
  simp only [formQuadratic, Submodule.coe_sub, LinearPMap.map_sub, inner_sub_left, inner_sub_right, Complex.sub_re]
  rw [form_real_symm A hA w v]
  ring

/-- On the operator domain the supremum of the dual scores is attained at
that same vector. -/
theorem formScore_le_quadratic (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (hPos : ∀ v : A.domain, 0 ≤ formQuadratic A v) (v w : A.domain) :
    formScore A (v : E) w ≤ formQuadratic A v := by
  have hp := hPos (v - w)
  rw [formQuadratic_sub A hA] at hp
  unfold formScore
  linarith

/-- Translating the test vector by a vector in the actual operator domain
splits the dual score into the corresponding two real terms. -/
theorem formScore_translate (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (u : E) (v w : A.domain) :
    formScore A (u - (v : E)) w + formScore A u v = formScore A u (v + w) := by
  simp only [formScore, formQuadratic_add A hA, LinearPMap.map_add, inner_sub_left, inner_add_right,
    Complex.sub_re, Complex.add_re]
  ring

omit [CompleteSpace E] in
/-- A residual at a large positive shift controls both the score defect and
the distance to the same operator-domain vector. -/
theorem positive_shift_score_estimate (A : E →ₗ.[ℂ] E) (u : E) (v : A.domain)
    (a : ℝ) (ha : 1 ≤ a) (hPos : 0 ≤ formQuadratic A v) (M : ℝ) (hM : 0 ≤ M)
    (hscore : formScore A u v ≤ M)
    (hShift : ‖A v + ((a ^ 2 : ℝ) : ℂ) • (v : E) - ((a ^ 2 : ℝ) : ℂ) • u‖ < 1) :
    ‖u - (v : E)‖ ≤ (M + 3) / a ∧ formQuadratic A v - (a ^ 2)⁻¹ ≤ formScore A u v := by
  let t := a ^ 2
  let d := A v + (t : ℂ) • (v : E) - (t : ℂ) • u
  have ht : 0 < t := by dsimp [t]; positivity
  have htd : ‖d‖ ≤ 1 := hShift.le
  have hsplit : (t : ℂ) • (u - (v : E)) = A v - d := by
    dsimp only [d]
    rw [smul_sub]
    abel
  have hInner : t * ((inner ℂ u (A v)).re - formQuadratic A v) =
      ‖A v‖ ^ 2 - (inner ℂ d (A v)).re := by
    have hi := congrArg (fun x : E ↦ (inner ℂ x (A v)).re) hsplit
    have hself : (inner ℂ (A v) (A v)).re = ‖A v‖ ^ 2 := by
      exact inner_self_eq_norm_sq (𝕜 := ℂ) (A v)
    change (inner ℂ ((t : ℂ) • (u - (v : E))) (A v)).re = (inner ℂ (A v - d) (A v)).re at hi
    simpa only [inner_smul_left, Complex.conj_ofReal, Complex.re_ofReal_mul, inner_sub_left,
      Complex.sub_re, formQuadratic, hself] using hi
  have hdA : (inner ℂ d (A v)).re ≤ ‖A v‖ := by
    exact (re_inner_le_norm (𝕜 := ℂ) d (A v)).trans (by simpa using mul_le_mul_of_nonneg_right htd (norm_nonneg (A v)))
  have hMass : t * formQuadratic A v + ‖A v‖ ^ 2 ≤ t * formScore A u v + 1 := by
    unfold formScore
    nlinarith only [hInner, hdA, sq_nonneg (‖A v‖ - 1)]
  have hDefect : formQuadratic A v - t⁻¹ ≤ formScore A u v := by
    have hd : t * (formQuadratic A v - t⁻¹) ≤ t * formScore A u v := by
      rw [mul_sub, mul_inv_cancel₀ ht.ne']
      nlinarith only [hMass, sq_nonneg ‖A v‖]
    exact (mul_le_mul_iff_right₀ ht).mp hd
  have hA2 : ‖A v‖ ^ 2 ≤ t * (M + 1) := by
    have hb := mul_le_mul_of_nonneg_left hscore ht.le
    have hP := mul_nonneg ht.le hPos
    have ht1 : 1 ≤ t := by dsimp [t]; nlinarith only [ha, sq_nonneg (a - 1)]
    linarith only [hMass, hb, hP, ht1]
  have hA : ‖A v‖ ≤ (M + 2) * a := by
    have hM2 : M + 1 ≤ (M + 2) ^ 2 := by nlinarith only [hM, sq_nonneg M]
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    calc
      ‖A v‖ ^ 2 ≤ t * (M + 1) := hA2
      _ ≤ t * (M + 2) ^ 2 := mul_le_mul_of_nonneg_left hM2 ht.le
      _ = ((M + 2) * a) ^ 2 := by dsimp [t]; ring
  have hn : t * ‖u - (v : E)‖ ≤ ‖A v‖ + ‖d‖ := by
    have hh := congrArg norm hsplit
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ht.le] at hh
    exact hh.le.trans (norm_sub_le _ _)
  have ha0 : 0 < a := by linarith
  refine ⟨(le_div_iff₀ ha0).mpr ?_, hDefect⟩
  have hBound : a * (a * ‖u - (v : E)‖) ≤ a * (M + 3) := by
    dsimp [t] at hn
    nlinarith only [hn, hA, htd, ha]
  simpa only [mul_comm ‖u - (v : E)‖ a] using (mul_le_mul_iff_right₀ ha0).mp hBound

end WP.V5.Spectral.OperatorFormCore
