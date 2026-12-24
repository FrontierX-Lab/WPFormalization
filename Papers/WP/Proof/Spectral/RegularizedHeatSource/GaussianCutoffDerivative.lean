import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

/-! Uniform integrable control of every derivative of the original Gaussian cutoff profile. -/

noncomputable section
set_option autoImplicit false

open Filter MeasureTheory Set
open scoped Topology ContDiff

namespace WP.V5.Stage1.RegularizedHeat

private theorem smoothTransition_iteratedDeriv_norm_bound (j : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z : ℝ, ‖iteratedDeriv j Real.smoothTransition z‖ ≤ M := by
  cases j with
  | zero =>
    refine ⟨1, zero_le_one, fun z => ?_⟩
    simpa only [iteratedDeriv_zero, Real.norm_of_nonneg (Real.smoothTransition.nonneg z)] using
      Real.smoothTransition.le_one z
  | succ j =>
    have hc : Continuous (fun z : ℝ => ‖iteratedDeriv (j + 1) Real.smoothTransition z‖) :=
      (Real.smoothTransition.contDiff.continuous_iteratedDeriv (j + 1)
        (by simp : ((j + 1 : ℕ) : ℕ∞ω) ≤ ∞)).norm
    obtain ⟨z, _, hz⟩ := isCompact_Icc.exists_isMaxOn
      (nonempty_Icc.mpr (zero_le_one : (0 : ℝ) ≤ 1)) hc.continuousOn
    refine ⟨‖iteratedDeriv (j + 1) Real.smoothTransition z‖, norm_nonneg _, fun x => ?_⟩
    by_cases hx : x ∈ Icc (0 : ℝ) 1
    · exact hz hx
    · have h : x < 0 ∨ 1 < x := by
        rcases lt_or_ge x 0 with h | h
        · exact Or.inl h
        · exact Or.inr (lt_of_not_ge (fun h' => hx ⟨h,h'⟩))
      have hzero : iteratedDeriv (j + 1) Real.smoothTransition x = 0 := by
        rcases h with h | h
        · have he : (Real.smoothTransition : ℝ → ℝ) =ᶠ[𝓝 x] fun _ => 0 := by
            filter_upwards [Iio_mem_nhds h] with y hy
            exact Real.smoothTransition.zero_of_nonpos (mem_Iio.mp hy).le
          simpa [iteratedDeriv_const] using he.iteratedDeriv_eq (j + 1)
        · have he : (Real.smoothTransition : ℝ → ℝ) =ᶠ[𝓝 x] fun _ => 1 := by
            filter_upwards [Ioi_mem_nhds h] with y hy
            exact Real.smoothTransition.one_of_one_le (mem_Ioi.mp hy).le
          simpa [iteratedDeriv_const] using he.iteratedDeriv_eq (j + 1)
      rw [hzero, norm_zero]
      exact norm_nonneg _

private structure GaussianTerm where
  order : ℕ
  degree : ℕ
  coefficient : ℝ

private def GaussianTerm.eval (q a : ℝ) (d : GaussianTerm) (x : ℝ) : ℝ :=
  d.coefficient * x^d.degree * Real.exp (-q*x^2) *
    iteratedDeriv d.order Real.smoothTransition (a-x^2)

private def GaussianTerm.differentiate (q : ℝ) (d : GaussianTerm) : List GaussianTerm :=
  [⟨d.order, d.degree - 1, d.coefficient * d.degree⟩,
   ⟨d.order, d.degree + 1, d.coefficient * (-2*q)⟩,
   ⟨d.order + 1, d.degree + 1, d.coefficient * (-2)⟩]

private theorem GaussianTerm.hasDerivAt_eval (q a x : ℝ) (d : GaussianTerm) :
    HasDerivAt (d.eval q a) (((d.differentiate q).map (fun b => b.eval q a x)).sum) x := by
  have hχ : HasDerivAt (iteratedDeriv d.order Real.smoothTransition)
      (iteratedDeriv (d.order + 1) Real.smoothTransition (a - x^2)) (a - x^2) := by
    rw [iteratedDeriv_succ]
    have hC : ContDiff ℝ (d.order + 1) Real.smoothTransition := Real.smoothTransition.contDiff
    exact (hC.differentiable_iteratedDeriv' d.order).differentiableAt.hasDerivAt
  have hX : HasDerivAt (fun y : ℝ => y^2) (2*x) x := by
    simpa using hasDerivAt_pow 2 x
  have hG : HasDerivAt (fun y : ℝ => Real.exp (-q*y^2))
      (Real.exp (-q*x^2)*(-q*(2*x))) x := (hX.const_mul (-q)).exp
  have hA : HasDerivAt (fun y : ℝ => a-y^2) (-(2*x)) x := hX.const_sub a
  convert (((hasDerivAt_pow d.degree x).const_mul d.coefficient).mul hG).mul (hχ.comp x hA)
    using 1
  · funext y
    simp only [GaussianTerm.eval, Function.comp_apply, Pi.mul_apply, neg_mul]
  · simp only [GaussianTerm.differentiate, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, GaussianTerm.eval, pow_succ, Function.comp_apply, Pi.mul_apply]
    ring

private theorem list_gaussianTerms_hasDerivAt (q a x : ℝ) (L : List GaussianTerm) :
    HasDerivAt (fun y => (L.map (fun d => d.eval q a y)).sum)
      (((L.flatMap (GaussianTerm.differentiate q)).map (fun d => d.eval q a x)).sum) x := by
  induction L with
  | nil => simpa using hasDerivAt_const x (0 : ℝ)
  | cons d L hL =>
    simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.map_append, List.sum_append]
    exact (d.hasDerivAt_eval q a x).add hL

private theorem iteratedDeriv_gaussianCutoff_terms (q : ℝ) (k : ℕ) :
    ∃ L : List GaussianTerm, ∀ a : ℝ, iteratedDeriv k
      (fun x : ℝ => Real.smoothTransition (a-x^2)*Real.exp (-q*x^2)) =
        fun x => (L.map (fun d => d.eval q a x)).sum := by
  induction k with
  | zero =>
    refine ⟨[⟨0, 0, 1⟩], fun a => ?_⟩
    funext x
    simp [GaussianTerm.eval, mul_comm]
  | succ k ih =>
    obtain ⟨L,hL⟩ := ih
    refine ⟨L.flatMap (GaussianTerm.differentiate q), fun a => ?_⟩
    rw [iteratedDeriv_succ, hL a]
    funext x
    exact (list_gaussianTerms_hasDerivAt q a x L).deriv

private theorem integrable_abs_pow_mul_gaussian {q : ℝ} (hq : 0 < q) (d : ℕ) :
    Integrable (fun x : ℝ => |x|^d * Real.exp (-q*x^2)) := by
  have hd : (-1 : ℝ) < (d : ℝ) :=
    lt_of_lt_of_le (by norm_num : (-1 : ℝ) < 0) (Nat.cast_nonneg _)
  have h := integrable_rpow_mul_exp_neg_mul_sq hq hd
  simpa only [norm_mul, Real.norm_eq_abs, Real.rpow_natCast, abs_pow,
    abs_of_nonneg (Real.exp_pos _).le] using h.norm

/-- The original cutoff Gaussian and all its ordinary derivatives have a single integrable
majorant, uniformly over every real value of the cutoff parameter. -/
theorem gaussianCutoff_iteratedDeriv_domination {q : ℝ} (hq : 0 < q) (k : ℕ) :
    ∃ w : ℝ → ℝ, Integrable w ∧ (∀ x, 0 ≤ w x) ∧ ∀ a x : ℝ,
      ‖iteratedDeriv k (fun y : ℝ => Real.smoothTransition (a-y^2)*Real.exp (-q*y^2)) x‖ ≤ w x := by
  choose M hM hBound using smoothTransition_iteratedDeriv_norm_bound
  obtain ⟨L,hL⟩ := iteratedDeriv_gaussianCutoff_terms q k
  let majorant (d : GaussianTerm) (x : ℝ) : ℝ :=
    (|d.coefficient| * M d.order) * (|x|^d.degree * Real.exp (-q*x^2))
  have hInt (d : GaussianTerm) : Integrable (majorant d) :=
    (integrable_abs_pow_mul_gaussian hq d.degree).const_mul _
  have hNonneg (d : GaussianTerm) (x : ℝ) : 0 ≤ majorant d x := by
    unfold majorant
    exact mul_nonneg (mul_nonneg (abs_nonneg _) (hM _)) (by positivity)
  have hTerm (d : GaussianTerm) (a x : ℝ) : ‖d.eval q a x‖ ≤ majorant d x := by
    simp only [GaussianTerm.eval, norm_mul, Real.norm_eq_abs, abs_pow,
      abs_of_nonneg (Real.exp_pos _).le, majorant]
    calc
      _ ≤ |d.coefficient| * |x|^d.degree * Real.exp (-q*x^2) * M d.order :=
        mul_le_mul_of_nonneg_left (hBound d.order (a-x^2)) (by positivity)
      _ = _ := by ring
  refine ⟨fun x => (L.map (fun d => majorant d x)).sum, ?_, ?_, fun a x => ?_⟩
  · clear hL
    induction L with
    | nil => simp
    | cons d L ih =>
      change Integrable (majorant d + fun x => (L.map (fun e => majorant e x)).sum)
      exact (hInt d).add ih
  · intro x
    clear hL
    induction L with
    | nil => simp
    | cons d L ih =>
      simpa only [List.map_cons, List.sum_cons] using add_nonneg (hNonneg d x) ih
  · rw [hL a]
    clear hL
    induction L with
    | nil => simp
    | cons d L ih =>
      simp only [List.map_cons, List.sum_cons]
      exact (norm_add_le _ _).trans (add_le_add (hTerm d a x) ih)

end WP.V5.Stage1.RegularizedHeat
