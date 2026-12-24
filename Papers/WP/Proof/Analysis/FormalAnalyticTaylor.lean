import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Algebra.BigOperators.Field

/-!
# Ordinary Taylor coefficients of scalar analytic functions

Taylor coefficients at zero preserve sums, products and multivariate polynomial
substitution. Analyticity supplies absolute coefficient convergence on a
positive radius, and finitely many series admit one common positive radius.
-/

noncomputable section
namespace WP.Analysis
open scoped BigOperators Topology NNReal ENNReal
set_option maxHeartbeats 1200000

/-- The ordinary scalar Taylor series at zero. -/
def scalarTaylor (f : ℝ → ℝ) : PowerSeries ℝ :=
  PowerSeries.mk (fun n => iteratedDeriv n f 0 / n.factorial)

@[simp] theorem scalarTaylor_coeff (f : ℝ → ℝ) (n : ℕ) :
    PowerSeries.coeff n (scalarTaylor f) = iteratedDeriv n f 0 / n.factorial := by
  simp [scalarTaylor]

@[simp] theorem scalarTaylor_coeff_zero (f : ℝ → ℝ) :
    PowerSeries.coeff 0 (scalarTaylor f) = f 0 := by simp

@[simp] theorem scalarTaylor_const (c : ℝ) : scalarTaylor (fun _ => c) = PowerSeries.C c := by
  ext n
  simp only [scalarTaylor_coeff, iteratedDeriv_const, PowerSeries.coeff_C]
  split_ifs with hn <;> simp_all

@[simp] theorem scalarTaylor_id : scalarTaylor (fun t => t) = PowerSeries.X := by
  ext n
  simp only [scalarTaylor_coeff, iteratedDeriv_fun_id_zero, PowerSeries.coeff_X]
  split_ifs with hn <;> simp_all

theorem scalarTaylor_congr {f g : ℝ → ℝ} (h : f =ᶠ[nhds 0] g) :
    scalarTaylor f = scalarTaylor g := by
  ext n
  simp only [scalarTaylor_coeff, h.iteratedDeriv_eq]

theorem scalarTaylor_add {f g : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0) :
    scalarTaylor (fun t => f t + g t) = scalarTaylor f + scalarTaylor g := by
  ext n
  simp only [scalarTaylor_coeff, map_add, iteratedDeriv_fun_add hf.contDiffAt hg.contDiffAt,
    add_div]

theorem scalarTaylor_mul {f g : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0) :
    scalarTaylor (fun t => f t * g t) = scalarTaylor f * scalarTaylor g := by
  ext n
  rw [scalarTaylor_coeff, iteratedDeriv_fun_mul hf.contDiffAt hg.contDiffAt,
    PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  rw [scalarTaylor_coeff, scalarTaylor_coeff, Nat.cast_choose ℝ hi']
  have hn : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  field_simp

theorem scalarTaylor_pow {f : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) (n : ℕ) :
    scalarTaylor (fun t => f t ^ n) = scalarTaylor f ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [pow_succ]
    rw [scalarTaylor_mul (f := fun t => f t ^ n) (hf.pow n) hf, ih]

theorem scalarTaylor_summable {f : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) :
    ∃ r : ℝ, 0 < r ∧ Summable (fun n => |PowerSeries.coeff n (scalarTaylor f)| * r ^ n) := by
  have hp := hf.hasFPowerSeriesAt
  obtain ⟨r, hr, hrp⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hp.radius_pos
  refine ⟨r, by exact_mod_cast hr, ?_⟩
  simpa only [FormalMultilinearSeries.ofScalars_norm, Real.norm_eq_abs, scalarTaylor_coeff]
    using (FormalMultilinearSeries.ofScalars ℝ (fun n => iteratedDeriv n f 0 / n.factorial)).summable_norm_mul_pow hrp


theorem scalarTaylor_eval_mvPolynomial {σ : Type*} (z : ℝ → σ → ℝ)
    (hz : ∀ s, AnalyticAt ℝ (fun t => z t s) 0) (P : MvPolynomial σ ℝ) :
    scalarTaylor (fun t => MvPolynomial.eval (z t) P) =
      MvPolynomial.eval₂ PowerSeries.C (fun s => scalarTaylor (fun t => z t s)) P := by
  apply P.induction_on (fun c => ?_) (fun P Q hP hQ => ?_) (fun P s hP => ?_)
  · simp
  · simp only [map_add, MvPolynomial.eval₂_add]
    rw [scalarTaylor_add (f := fun t => MvPolynomial.eval (z t) P)
      (g := fun t => MvPolynomial.eval (z t) Q) (AnalyticAt.aeval_mvPolynomial hz P)
      (AnalyticAt.aeval_mvPolynomial hz Q), hP, hQ]
  · simp only [map_mul, MvPolynomial.eval_X, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]
    rw [scalarTaylor_mul (f := fun t => MvPolynomial.eval (z t) P)
      (AnalyticAt.aeval_mvPolynomial hz P) (hz s), hP]


theorem scalarTaylor_coeff_of_hasFPowerSeries {f : ℝ → ℝ}
    {p : FormalMultilinearSeries ℝ ℝ ℝ} (hp : HasFPowerSeriesAt f p 0) (n : ℕ) :
    PowerSeries.coeff n (scalarTaylor f) = p.coeff n := by
  have heq := hp.analyticAt.hasFPowerSeriesAt.eq_formalMultilinearSeries hp
  simpa using congrArg (fun q : FormalMultilinearSeries ℝ ℝ ℝ => q.coeff n) heq

theorem powerSeries_summable_mono (U : PowerSeries ℝ) {r R : ℝ} (hr : 0 ≤ r) (hrR : r ≤ R)
    (hR : Summable (fun n => |PowerSeries.coeff n U| * R ^ n)) :
    Summable (fun n => |PowerSeries.coeff n U| * r ^ n) := by
  apply hR.of_nonneg_of_le
  · intro n
    exact mul_nonneg (abs_nonneg _) (pow_nonneg hr _)
  · intro n
    gcongr

theorem finite_family_common_radius {ι : Type*} [Fintype ι] (U : ι → PowerSeries ℝ)
    (h : ∀ i, ∃ r : ℝ, 0 < r ∧ Summable (fun n => |PowerSeries.coeff n (U i)| * r ^ n)) :
    ∃ r : ℝ, 0 < r ∧ ∀ i, Summable (fun n => |PowerSeries.coeff n (U i)| * r ^ n) := by
  classical
  have hs (s : Finset ι) : ∃ r : ℝ, 0 < r ∧
      ∀ i ∈ s, Summable (fun n => |PowerSeries.coeff n (U i)| * r ^ n) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1, by norm_num, by simp⟩
    | @insert i s hi ih =>
      obtain ⟨r, hr, hri⟩ := h i
      obtain ⟨R, hR, hRs⟩ := ih
      refine ⟨min r R, lt_min hr hR, ?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact powerSeries_summable_mono _ (le_min hr.le hR.le) (min_le_left _ _) hri
      · exact powerSeries_summable_mono _ (le_min hr.le hR.le) (min_le_right _ _) (hRs j hj)
  obtain ⟨r, hr, hs⟩ := hs Finset.univ
  exact ⟨r, hr, fun i => hs i (Finset.mem_univ i)⟩


end WP.Analysis
