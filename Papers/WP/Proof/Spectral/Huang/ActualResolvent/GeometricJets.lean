import Papers.WP.Proof.Spectral.Huang.ActualResolvent.Cutoff
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecificLimits.Normed

/-! Actual resolvent geometric polynomials converge in EVERY finite jet
on the original CLOSED multiplier interval. All boundary cases retained. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency.types false
namespace WP.V5.Spectral.ActualResolvent
open Set Filter MeasureTheory Polynomial
open scoped _root_.Topology

def geometricPolynomial (v : ℝ) (N : ℕ) : Polynomial ℝ :=
  ∑ n ∈ Finset.range N, Polynomial.C (1/v^(n+1)) * Polynomial.X^n

def geometricPartial (v : ℝ) (N : ℕ) (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.range N, x^n/v^(n+1)

lemma geometric_partial_eval (v : ℝ) (N : ℕ) :
    geometricPartial v N = fun x => (geometricPolynomial v N).eval x := by
  funext x
  simp only [geometricPartial, geometricPolynomial, Polynomial.eval_finsetSum,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, one_div]
  apply Finset.sum_congr rfl
  intro n _hn
  ring

def geometricJetTerm (v : ℝ) (j n : ℕ) (x : ℝ) : ℝ :=
  iteratedDeriv j (fun y : ℝ => y^n/v^(n+1)) x

def geometricJetMajorant (r v : ℝ) (j n : ℕ) : ℝ :=
  (n.descFactorial j : ℝ)*r^n/v^(n+1)

lemma geometric_jet_bound (r v : ℝ) (hr : 1 ≤ r) (hv : 0 < v)
    (j n : ℕ) (x : ℝ) (hx : x ∈ Icc (-r) r) :
    ‖geometricJetTerm v j n x‖ ≤ geometricJetMajorant r v j n := by
  have hax : |x| ≤ r := abs_le.mpr hx
  have hp : |x|^(n-j) ≤ r^n :=
    (pow_le_pow_left₀ (abs_nonneg x) hax _).trans (pow_le_pow_right₀ hr (Nat.sub_le n j))
  rw [geometricJetTerm, iteratedDeriv_div_const, iteratedDeriv_pow, norm_div, norm_mul]
  simp only [Real.norm_eq_abs, abs_pow, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (n.descFactorial j)),
    abs_of_pos hv]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg _)) (by positivity)

lemma geometric_jet_majorant_summable (r v : ℝ) (hr : 1 ≤ r) (hv : r < v) (j : ℕ) :
    Summable (geometricJetMajorant r v j) := by
  have hv0 : 0 < v := by linarith
  have hrv : ‖r/v‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (by linarith) hv0.le)]
    exact (div_lt_one hv0).mpr hv
  have hh := (summable_descFactorial_mul_geometric_of_norm_lt_one j hrv).div_const v
  convert hh using 1
  funext n
  dsimp [geometricJetMajorant]
  rw [div_pow, pow_succ]
  ring

lemma geometric_jet_hasDerivAt (v : ℝ) (j n : ℕ) (x : ℝ) :
    HasDerivAt (geometricJetTerm v j n) (geometricJetTerm v (j+1) n x) x := by
  have hd : ContDiff ℝ (j+1) (fun y : ℝ => y^n/v^(n+1)) := by fun_prop
  change HasDerivAt (iteratedDeriv j (fun y : ℝ => y^n/v^(n+1)))
    (iteratedDeriv (j+1) (fun y : ℝ => y^n/v^(n+1)) x) x
  rw [iteratedDeriv_succ]
  exact (ContDiff.differentiable_iteratedDeriv' j hd x).hasDerivAt

lemma geometric_jet_sum_hasDerivAt (r v : ℝ) (hr : 1 ≤ r) (hv : r < v)
    (j : ℕ) (x : ℝ) (hx : x ∈ Ioo (-r) r) :
    HasDerivAt (fun y => ∑' n : ℕ, geometricJetTerm v j n y)
      (∑' n : ℕ, geometricJetTerm v (j+1) n x) x := by
  have hv0 : 0 < v := by linarith
  have h0 : (0 : ℝ) ∈ Ioo (-r) r := by constructor <;> linarith
  have hs : Summable (fun n : ℕ => geometricJetTerm v j n 0) :=
    Summable.of_norm_bounded (geometric_jet_majorant_summable r v hr hv j)
      (fun n => geometric_jet_bound r v hr hv0 j n 0 ⟨h0.1.le, h0.2.le⟩)
  exact hasDerivAt_tsum_of_isPreconnected (geometric_jet_majorant_summable r v hr hv (j+1))
    isOpen_Ioo isPreconnected_Ioo
    (fun n y _hy => geometric_jet_hasDerivAt v j n y)
    (fun n y hy => geometric_jet_bound r v hr hv0 (j+1) n y ⟨hy.1.le, hy.2.le⟩)
    h0 hs hx


lemma geometric_jet_zero_sum (r v : ℝ) (hr : 1 ≤ r) (hv : r < v)
    (x : ℝ) (hx : x ∈ Ioo (-r) r) :
    (∑' n : ℕ, geometricJetTerm v 0 n x) = 1/(v-x) := by
  have hv0 : 0 < v := by linarith
  have hax : |x| < v := (abs_lt.mpr hx).trans hv
  have hnorm : ‖x/v‖ < 1 := by
    rw [norm_div, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hv0]
    exact (div_lt_one hv0).mpr hax
  have hh := (hasSum_geometric_of_norm_lt_one hnorm).div_const v
  have heq : (fun n : ℕ => geometricJetTerm v 0 n x) = (fun n : ℕ => (x/v)^n/v) := by
    funext n
    simp only [geometricJetTerm, iteratedDeriv_zero, div_pow, pow_succ]
    ring
  rw [heq, hh.tsum_eq]
  have hid : 1-x/v = (v-x)/v := by rw [sub_div, div_self hv0.ne']
  rw [hid, inv_div]
  field_simp

lemma geometric_jet_sum_eq (r v : ℝ) (hr : 1 ≤ r) (hv : r < v) (j : ℕ) :
    ∀ x ∈ Ioo (-r) r, (∑' n : ℕ, geometricJetTerm v j n x) =
      iteratedDeriv j (fun y : ℝ => 1/(v-y)) x := by
  induction j with
  | zero =>
      intro x hx
      simpa only [iteratedDeriv_zero] using geometric_jet_zero_sum r v hr hv x hx
  | succ j ih =>
      intro x hx
      have heq : (fun y => ∑' n : ℕ, geometricJetTerm v j n y) =ᶠ[𝓝 x]
          iteratedDeriv j (fun y : ℝ => 1/(v-y)) := by
        filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
        exact ih y hy
      have hd := geometric_jet_sum_hasDerivAt r v hr hv j x hx
      rw [← hd.deriv, heq.deriv_eq, iteratedDeriv_succ]

lemma geometric_partial_jet (v : ℝ) (N j : ℕ) (x : ℝ) :
    iteratedDeriv j (geometricPartial v N) x =
      ∑ n ∈ Finset.range N, geometricJetTerm v j n x := by
  unfold geometricPartial geometricJetTerm
  exact iteratedDeriv_fun_sum (fun n _hn => by fun_prop)

/-- Every derivative order converges uniformly on the ORIGINAL closed interval.
The intermediate larger interval is only used to justify differentiation. -/
theorem geometric_partial_tendstoUniformlyOn_jet (a v : ℝ) (ha : 1 ≤ a) (hv : a < v)
    (j : ℕ) : TendstoUniformlyOn (fun N => iteratedDeriv j (geometricPartial v N))
      (iteratedDeriv j (fun x : ℝ => 1/(v-x))) atTop (Icc 0 a) := by
  let r := (a+v)/2
  have hr : 1 ≤ r := by dsimp [r]; linarith
  have har : a < r := by dsimp [r]; linarith
  have hrv : r < v := by dsimp [r]; linarith
  have hv0 : 0 < v := by linarith
  have hu := tendstoUniformlyOn_tsum_nat (geometric_jet_majorant_summable r v hr hrv j)
    (s := Icc (-r) r) (fun n x hx => geometric_jet_bound r v hr hv0 j n x hx)
  have hsub : Icc 0 a ⊆ Icc (-r) r := by
    intro x hx
    constructor <;> linarith [hx.1, hx.2]
  have hu' := hu.mono hsub
  have hu'' := hu'.congr_right (fun x hx => geometric_jet_sum_eq r v hr hrv j x
    ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  exact hu''.congr (Eventually.of_forall (fun N x _hx => (geometric_partial_jet v N j x).symm))

end WP.V5.Spectral.ActualResolvent
