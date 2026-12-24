import Papers.WP.Proof.Local.SourceRootFunctional.SublinearTail

/-! Analytic realization of the precise outside-cusp truncation in (S.6).
The positive formal factorization remains convergent throughout the actual cusp disk. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace WP.V5.RootFunctional

open Finset PowerSeries Set
open WP.PositiveConvolution WP.V5.Stage1.BoundaryGraph
open WP.V5.Stage1.GraphCoefficient WP.V5.Task2.CriticalMoving
open scoped BigOperators Classical Topology ENNReal

private def scalarSeries (F : PowerSeries ℝ) : FormalMultilinearSeries ℂ ℂ ℂ :=
  FormalMultilinearSeries.ofScalars ℂ (fun n => ↑(PowerSeries.coeff n F : ℝ))

/-- Complex evaluation of a real formal series by its scalar power series. -/
def realSeriesValue (F : PowerSeries ℝ) : ℂ → ℂ := (scalarSeries F).sum

theorem realSeriesValue_apply (F : PowerSeries ℝ) (z : ℂ) :
    realSeriesValue F z = ∑' n, (↑(PowerSeries.coeff n F : ℝ) : ℂ) * z ^ n := by
  simpa only [realSeriesValue, scalarSeries, FormalMultilinearSeries.ofScalarsSum, smul_eq_mul] using
    (FormalMultilinearSeries.ofScalars_sum_eq
      (fun n => (↑(PowerSeries.coeff n F : ℝ) : ℂ)) z)

private def SeriesSummable (F : PowerSeries ℝ) : Prop :=
  ∀ x ∈ Ioo (0 : ℝ) xCritical, Summable (fun n => PowerSeries.coeff n F * x ^ n)

private theorem seriesSummable_of_analyticAt (f : ℂ → ℂ)
    (hf : ∀ z : ℂ, ‖z‖ < xCritical → AnalyticAt ℂ f z)
    (hreal : Analysis.RealCoefficients f) : SeriesSummable (Analysis.realTaylor f) := by
  intro x hx
  have hx' : ‖(x : ℂ)‖ < xCritical := by
    simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx.1] using hx.2
  have h := Complex.reCLM.hasSum (analytic_ball_hasSum f xCritical
    Analysis.xCritical_pos_parameter hf (x : ℂ) hx')
  have hcoeff (n : ℕ) : WP.coeff f n = (WP.realCoeff f n : ℂ) := by
    apply Complex.ext
    · rfl
    · simpa only [Complex.ofReal_im] using hreal n
  apply h.summable.congr
  intro n
  simp only [hcoeff n, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
    Complex.reCLM_apply, Complex.ofReal_re, Analysis.realTaylor_coeff]

private theorem shift_summable {F : PowerSeries ℝ} (hF : SeriesSummable F) (k : ℕ) :
    SeriesSummable (PowerSeries.mk (fun n => PowerSeries.coeff (n + k) F)) := by
  intro x hx
  have hp : x ^ k ≠ 0 := pow_ne_zero _ hx.1.ne'
  apply (((summable_nat_add_iff k).mpr (hF x hx)).mul_right (x ^ k)⁻¹).congr
  intro n
  simp only [PowerSeries.coeff_mk, pow_add, mul_assoc, mul_inv_cancel₀ hp, mul_one]

private theorem eval_coeff_mul {α : Type*} [CommSemiring α]
    (F G : PowerSeries α) (x : α) (n : ℕ) :
    PowerSeries.coeff n (F * G) * x ^ n =
      ∑ p ∈ antidiagonal n, ((PowerSeries.coeff p.1 F) * x ^ p.1) *
        ((PowerSeries.coeff p.2 G) * x ^ p.2) := by
  rw [PowerSeries.coeff_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro p hp
  rw [← (mem_antidiagonal.mp hp), pow_add]
  ring

private theorem SeriesSummable.mul {F G : PowerSeries ℝ}
    (hF : SeriesSummable F) (hG : SeriesSummable G) :
    SeriesSummable (F * G) := by
  intro x hx
  have h := summable_sum_mul_antidiagonal_of_summable_mul
    (summable_mul_of_summable_norm (hF x hx).norm (hG x hx).norm)
  exact h.congr (fun n => (eval_coeff_mul F G x n).symm)

private theorem SeriesSummable.prod {ι : Type*} (s : Finset ι)
    (F : ι → PowerSeries ℝ) (h : ∀ i ∈ s, SeriesSummable (F i)) :
    SeriesSummable (∏ i ∈ s, F i) := by
  induction s using Finset.induction_on with
  | empty =>
    intro x hx
    apply summable_of_ne_finset_zero (s := {0})
    intro n hn
    simp [PowerSeries.coeff_one, show n ≠ 0 by simpa using hn]
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).mul
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

private theorem SeriesSummable.sum {ι : Type*} (s : Finset ι)
    (F : ι → PowerSeries ℝ) (h : ∀ i ∈ s, SeriesSummable (F i)) :
    SeriesSummable (∑ i ∈ s, F i) := by
  induction s using Finset.induction_on with
  | empty => intro x hx; simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    intro x hx
    simpa only [map_add, add_mul] using
      (h i (Finset.mem_insert_self _ _) x hx).add
        (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)) x hx)

private theorem seriesSummable_X_pow (k : ℕ) :
    SeriesSummable ((PowerSeries.X : PowerSeries ℝ) ^ k) := by
  intro x hx
  apply summable_of_ne_finset_zero (s := {k})
  intro n hn
  simp [PowerSeries.coeff_X_pow, show n ≠ k by simpa using hn]

private theorem SeriesSummable.keep {F : PowerSeries ℝ} (hF : SeriesSummable F)
    (k : ℕ) : SeriesSummable (keepDegrees k F) := by
  intro x hx
  exact ((summable_nat_add_iff k).mp
    (((summable_nat_add_iff k).mpr (hF x hx)).congr (fun n => by
      simp [keepDegrees, PowerSeries.coeff_mk])))

private theorem scalarSeries_disk {F : PowerSeries ℝ} (hF : SeriesSummable F) :
    Metric.ball (0 : ℂ) xCritical ⊆ Metric.eball 0 (scalarSeries F).radius := by
  intro z hz
  rw [Metric.mem_ball, dist_zero_right] at hz
  rw [Metric.mem_eball, edist_zero_right]
  obtain ⟨x, hxz, hxc⟩ := exists_between hz
  have hx : 0 < x := (norm_nonneg z).trans_lt hxz
  let a : NNReal := ⟨x, hx.le⟩
  have h := (scalarSeries F).le_radius_of_summable (r := a) <| by
    change Summable (fun n => ‖scalarSeries F n‖ * x ^ n)
    simpa only [scalarSeries, FormalMultilinearSeries.ofScalars_norm, Complex.norm_real,
      Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hx] using (hF x ⟨hx, hxc⟩).norm
  exact (by exact_mod_cast hxz : ‖z‖ₑ < (a : ℝ≥0∞)).trans_le h

private theorem zero_mem_cusp_disk : (0 : ℂ) ∈ Metric.ball 0 xCritical := by
  simpa only [Metric.mem_ball, dist_self] using Analysis.xCritical_pos_parameter

private theorem coeff_realSeriesValue {F : PowerSeries ℝ} (hF : SeriesSummable F)
    (n : ℕ) : WP.coeff (realSeriesValue F) n = (↑(PowerSeries.coeff n F : ℝ) : ℂ) := by
  have hpos : 0 < (scalarSeries F).radius := by
    simpa only [Metric.mem_eball, edist_self] using scalarSeries_disk hF zero_mem_cusp_disk
  have hD := ((scalarSeries F).hasFPowerSeriesOnBall hpos).factorial_smul (1 : ℂ) n
  rw [← iteratedDeriv_eq_iteratedFDeriv] at hD
  have he : iteratedDeriv n (realSeriesValue F) 0 =
      (n.factorial : ℂ) * (↑(PowerSeries.coeff n F : ℝ) : ℂ) := by
    simpa only [realSeriesValue, scalarSeries, FormalMultilinearSeries.ofScalars_apply_eq,
      one_pow, smul_eq_mul, mul_one, nsmul_eq_mul] using hD.symm
  rw [WP.coeff, he, mul_comm, mul_div_cancel_right₀]
  exact_mod_cast n.factorial_ne_zero

private theorem analytic_realSeriesValue {F : PowerSeries ℝ} (hF : SeriesSummable F) :
    AnalyticOnNhd ℂ (realSeriesValue F) (Metric.ball 0 xCritical) :=
  (FormalMultilinearSeries.analyticOnNhd (p := scalarSeries F)).mono (scalarSeries_disk hF)

private theorem realTaylor_realSeriesValue {F : PowerSeries ℝ} (hF : SeriesSummable F) :
    Analysis.realTaylor (realSeriesValue F) = F := by
  ext n
  simp only [Analysis.realTaylor_coeff, WP.realCoeff, coeff_realSeriesValue hF, Complex.ofReal_re]

private theorem realSeriesValue_eq_of_analytic (f : ℂ → ℂ)
    (hf : ∀ z : ℂ, ‖z‖ < xCritical → AnalyticAt ℂ f z)
    (hreal : Analysis.RealCoefficients f) (z : ℂ) (hz : ‖z‖ < xCritical) :
    f z = realSeriesValue (Analysis.realTaylor f) z := by
  rw [realSeriesValue_apply]
  have hs := analytic_ball_hasSum f xCritical Analysis.xCritical_pos_parameter hf z hz
  rw [← hs.tsum_eq]
  apply tsum_congr
  intro n
  congr 1
  apply Complex.ext
  · simp [WP.realCoeff]
  · simpa using hreal n

private theorem marked_analyticAt (P : PsiTheory) (g p : ℕ)
    (z : ℂ) (hz : ‖z‖ < xCritical) :
    AnalyticAt ℂ (iteratedDeriv p (Phi P g)) z := by
  simpa only [iteratedDeriv_eq_iterate] using (Phi_analyticAt_open_disk P g z hz).iterated_deriv p

private theorem cuspSeries_summable (P : PsiTheory) (g p : ℕ) (hp : 1 ≤ p) :
    SeriesSummable (cuspSeries P g p) :=
  seriesSummable_of_analyticAt _ (marked_analyticAt P g p)
    (fun n => (marked_positiveJets P g p hp).coefficient_nonneg n |>.2)

private theorem outside_summable (D : ComplementaryAllocation) (P : PsiTheory) :
    SeriesSummable (outsideCuspSeries D P) := by
  unfold outsideCuspSeries
  apply SeriesSummable.prod
  intro i hi
  exact shift_summable (cuspSeries_summable P _ _ (D.degree_pos i)) (forcedCusps D i)

private theorem sublinearTruncatedSeries_summable (D : ComplementaryAllocation)
    (P : PsiTheory) (r : ℕ) : SeriesSummable (sublinearTruncatedSeries D P r) := by
  unfold sublinearTruncatedSeries
  exact (cuspSeries_summable P _ _ (D.degree_pos D.root)).mul
    ((seriesSummable_X_pow _).mul ((outside_summable D P).keep _))

private theorem universalV_analyticAt (P : PsiTheory) (z : ℂ)
    (hz : ‖z‖ < xCritical) : AnalyticAt ℂ (universalV P) z :=
  marked_analyticAt P 0 3 z hz

private theorem summable_positive_factor
    (P : PsiTheory) (q : ℕ) (F R : PowerSeries ℝ)
    (hF : SeriesSummable F) (hR : ∀ n, 0 ≤ PowerSeries.coeff n R)
    (heq : F = (cuspSeries P 0 3) ^ q * R) :
    SeriesSummable R := by
  let U := (cuspSeries P 0 3) ^ q
  have hwpow (k : ℕ) : ∀ n, 0 ≤ PowerSeries.coeff n ((cuspSeries P 0 3) ^ k) := by
    induction k with
    | zero => intro n; simp [PowerSeries.coeff_one]; split_ifs <;> norm_num
    | succ k ih =>
      rw [pow_succ]
      apply coeff_mul_nonnegative _ _ ih
      intro n
      simpa only [cuspSeries, PowerSeries.coeff_mk] using
        (marked_positiveJets P 0 3 (by norm_num)).coefficient_nonneg n |>.1
  have hconst : 0 < PowerSeries.coeff 0 U := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff]
    dsimp [U]
    rw [map_pow, ← PowerSeries.coeff_zero_eq_constantCoeff]
    simp only [cuspSeries, PowerSeries.coeff_mk]
    exact pow_pos (marked_coefficient_pos P 0 3 0 (by norm_num) (by norm_num [Stable])) _
  have hineq (n : ℕ) : PowerSeries.coeff n R ≤
      PowerSeries.coeff n F / PowerSeries.coeff 0 U := by
    apply (le_div_iff₀ hconst).mpr
    rw [heq, PowerSeries.coeff_mul, mul_comm]
    exact Finset.single_le_sum
      (fun p _ => mul_nonneg (hwpow q p.1) (hR p.2))
      (show (0, n) ∈ antidiagonal n from mem_antidiagonal.mpr (zero_add n))
  intro x hx
  apply Summable.of_nonneg_of_le (fun n => mul_nonneg (hR n) (pow_nonneg hx.1.le n)) _
    ((hF x hx).mul_right (PowerSeries.coeff 0 U)⁻¹)
  intro n
  have h := mul_le_mul_of_nonneg_right (hineq n) (pow_nonneg hx.1.le n)
  simpa only [div_eq_mul_inv, mul_right_comm] using h

/-- The actual sum of the (S.6) series over a fixed pattern factors into the
same universal power and a real, nonnegative analytic residual. -/
theorem sum_sublinear_truncated_analytic_factor {ι : Type*} (s : Finset ι)
    (data : ι → ComplementaryAllocation) (P : PsiTheory) (r g b : ℕ)
    (hCommon : ∀ i ∈ s, (data i).g = g ∧ (data i).blocks = b)
    (hg : ∀ i ∈ s, 2 * (data i).carrierGenus + (data i).slots ≤ g) :
    ∃ R : ℂ → ℂ, AnalyticOnNhd ℂ R (Metric.ball 0 xCritical) ∧
      (∀ j, 0 ≤ realCoeff R j ∧ (WP.coeff R j).im = 0) ∧
      Analysis.realTaylor (fun z => universalV P z ^ (g / b) * R z) =
        ∑ i ∈ s, sublinearTruncatedSeries (data i) P r ∧
      EqOn (fun z => universalV P z ^ (g / b) * R z)
        (realSeriesValue (∑ i ∈ s, sublinearTruncatedSeries (data i) P r))
        (Metric.ball 0 xCritical) := by
  let F := ∑ i ∈ s, sublinearTruncatedSeries (data i) P r
  obtain ⟨R, hR, heq⟩ := sum_sublinear_truncated_positive_factor s data P r g b hCommon hg
  have hF : SeriesSummable F := SeriesSummable.sum _ _
    (fun i _ => sublinearTruncatedSeries_summable (data i) P r)
  have hs := summable_positive_factor P (g / b) F R hF hR heq
  let A := realSeriesValue R
  have ha := analytic_realSeriesValue hs
  have hcoeff (n : ℕ) : 0 ≤ WP.realCoeff A n ∧ (WP.coeff A n).im = 0 := by
    dsimp only [A, WP.realCoeff]
    rw [coeff_realSeriesValue hs, Complex.ofReal_re, Complex.ofReal_im]
    exact ⟨hR n, rfl⟩
  have h0 : (0 : ℂ) ∈ Metric.ball 0 xCritical := by
    simpa only [Metric.mem_ball, dist_self] using Analysis.xCritical_pos_parameter
  have hV := universalV_analyticAt P 0 (by simpa using Analysis.xCritical_pos_parameter)
  have hVR : Analysis.RealCoefficients (universalV P) :=
    fun n => (universalV_positiveJets P |>.coefficient_nonneg n).2
  let f : ℂ → ℂ := fun z => universalV P z ^ (g / b) * A z
  have hTaylor : Analysis.realTaylor f = F := calc
    _ = Analysis.realTaylor (fun z => universalV P z ^ (g / b)) * Analysis.realTaylor A :=
      Analysis.realTaylor_mul (f := fun z => universalV P z ^ (g / b))
        (g := A) (hV.pow _) (ha 0 h0)
        (Analysis.realCoefficients_pow hV hVR _) (fun n => (hcoeff n).2)
    _ = (cuspSeries P 0 3) ^ (g / b) * R := by
      rw [Analysis.realTaylor_pow hV hVR, realTaylor_realSeriesValue hs]
      rfl
    _ = F := heq.symm
  have hf (z : ℂ) (hz : ‖z‖ < xCritical) : AnalyticAt ℂ f z :=
    ((universalV_analyticAt P z hz).pow _).mul (ha z (by simpa [Metric.mem_ball, dist_zero_right] using hz))
  have hfreal : Analysis.RealCoefficients f := fun n =>
    ((PositiveJets.mul (f := fun z => universalV P z ^ (g / b)) (g := A)
      (hV.pow _) (ha 0 h0) ((universalV_positiveJets P).pow hV _)
      (PositiveJets.of_coefficients (fun k => (hcoeff k).1) (fun k => (hcoeff k).2))).coefficient_nonneg n).2
  refine ⟨A, ha, hcoeff, hTaylor, ?_⟩
  intro z hz
  change f z = realSeriesValue F z
  rw [realSeriesValue_eq_of_analytic f hf hfreal _ (by simpa [Metric.mem_ball, dist_zero_right] using hz),
    hTaylor]

private theorem realSeriesValue_hasSum {F : PowerSeries ℝ} (hF : SeriesSummable F)
    (z : ℂ) (hz : ‖z‖ < xCritical) :
    HasSum (fun n => (↑(PowerSeries.coeff n F : ℝ) : ℂ) * z ^ n) (realSeriesValue F z) := by
  have h := (scalarSeries F).hasSum (scalarSeries_disk hF
    (by simpa only [Metric.mem_ball, dist_zero_right] using hz))
  simpa only [realSeriesValue, scalarSeries, FormalMultilinearSeries.ofScalars_apply_eq,
    smul_eq_mul] using h

private theorem realSeriesValue_add {F G : PowerSeries ℝ} (hF : SeriesSummable F)
    (hG : SeriesSummable G) (z : ℂ) (hz : ‖z‖ < xCritical) :
    realSeriesValue (F + G) z = realSeriesValue F z + realSeriesValue G z := by
  have hs := (realSeriesValue_hasSum hF z hz).add (realSeriesValue_hasSum hG z hz)
  rw [realSeriesValue_apply]
  simpa only [map_add, Complex.ofReal_add, add_mul] using hs.tsum_eq

/-- Evaluate the finite genus sum on the common disk. -/
theorem realSeriesValue_sum_sublinearTruncatedSeries {ι : Type*} (s : Finset ι)
    (data : ι → ComplementaryAllocation) (P : PsiTheory) (r : ℕ)
    (z : ℂ) (hz : ‖z‖ < xCritical) :
    realSeriesValue (∑ i ∈ s, sublinearTruncatedSeries (data i) P r) z =
      ∑ i ∈ s, realSeriesValue (sublinearTruncatedSeries (data i) P r) z := by
  induction s using Finset.induction_on with
  | empty => simp [realSeriesValue_apply]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, realSeriesValue_add, ih]
    · exact sublinearTruncatedSeries_summable _ P r
    · exact SeriesSummable.sum _ _ (fun j _ => sublinearTruncatedSeries_summable _ P r)
    · exact hz

private theorem realSeriesValue_mul {F G : PowerSeries ℝ} (hF : SeriesSummable F)
    (hG : SeriesSummable G) (z : ℂ) (hz : ‖z‖ < xCritical) :
    realSeriesValue (F * G) z = realSeriesValue F z * realSeriesValue G z := by
  let a (n : ℕ) : ℂ := (↑(PowerSeries.coeff n F : ℝ) : ℂ) * z ^ n
  let b (n : ℕ) : ℂ := (↑(PowerSeries.coeff n G : ℝ) : ℂ) * z ^ n
  have hf : Summable a := (realSeriesValue_hasSum hF z hz).summable
  have hg : Summable b := (realSeriesValue_hasSum hG z hz).summable
  calc
    _ = ∑' n, (↑(PowerSeries.coeff n (F * G) : ℝ) : ℂ) * z ^ n := realSeriesValue_apply _ _
    _ = ∑' n, ∑ p ∈ antidiagonal n, a p.1 * b p.2 := by
      apply tsum_congr
      intro n
      simp only [PowerSeries.coeff_mul, Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro p hp
      dsimp [a, b]
      rw [← (mem_antidiagonal.mp hp), pow_add]
      ring
    _ = (∑' n, a n) * (∑' n, b n) :=
      (hf.tsum_mul_tsum_eq_tsum_sum_antidiagonal hg
        (summable_mul_of_summable_norm hf.norm hg.norm)).symm
    _ = _ := by rw [realSeriesValue_apply, realSeriesValue_apply]

@[simp] private theorem realSeriesValue_X_pow (k : ℕ) (z : ℂ) :
    realSeriesValue ((PowerSeries.X : PowerSeries ℝ) ^ k) z = z ^ k := by
  rw [realSeriesValue_apply, tsum_eq_single k]
  · simp [PowerSeries.coeff_X_pow]
  · intro n hn
    simp [PowerSeries.coeff_X_pow, hn]

private theorem realSeriesValue_prod {ι : Type*} (s : Finset ι)
    (F : ι → PowerSeries ℝ) (hF : ∀ i ∈ s, SeriesSummable (F i))
    (z : ℂ) (hz : ‖z‖ < xCritical) :
    realSeriesValue (∏ i ∈ s, F i) z = ∏ i ∈ s, realSeriesValue (F i) z := by
  induction s using Finset.induction_on with
  | empty => simpa using realSeriesValue_X_pow 0 z
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, realSeriesValue_mul, ih]
    · exact fun j hj => hF j (Finset.mem_insert_of_mem hj)
    · exact hF i (Finset.mem_insert_self _ _)
    · exact SeriesSummable.prod _ _ (fun j hj => hF j (Finset.mem_insert_of_mem hj))
    · exact hz

/-- With a real evaluation parameter the series value is real. -/
theorem realSeriesValue_im (F : PowerSeries ℝ) (x : ℝ) :
    (realSeriesValue F (x : ℂ)).im = 0 := by
  rw [realSeriesValue_apply]
  by_cases hs : Summable (fun n => (↑(PowerSeries.coeff n F : ℝ) : ℂ) * (x : ℂ) ^ n)
  · have h := Complex.imCLM.hasSum hs.hasSum
    have h0 : HasSum (fun _ : ℕ => (0 : ℝ))
        (∑' n, (↑(PowerSeries.coeff n F : ℝ) : ℂ) * (x : ℂ) ^ n).im := by
      simpa only [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.imCLM_apply,
        Complex.ofReal_im] using h
    exact h0.unique hasSum_zero
  · rw [tsum_eq_zero_of_not_summable hs, Complex.zero_im]

private theorem realSeriesValue_re_of_summable {F : PowerSeries ℝ} (hF : SeriesSummable F)
    (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) xCritical) :
    (realSeriesValue F (x : ℂ)).re = ∑' n, PowerSeries.coeff n F * x ^ n := by
  have hz : ‖(x : ℂ)‖ < xCritical := by
    simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx.1] using hx.2
  have h := Complex.reCLM.hasSum (realSeriesValue_hasSum hF (x : ℂ) hz)
  exact (show HasSum (fun n => PowerSeries.coeff n F * x ^ n)
    (realSeriesValue F (x : ℂ)).re by
      simpa only [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.reCLM_apply,
        Complex.ofReal_re] using h).tsum_eq.symm

private theorem cuspSeries_value (P : PsiTheory) (g p : ℕ) (hp : 1 ≤ p) (z : ℂ)
    (hz : ‖z‖ < xCritical) :
    realSeriesValue (cuspSeries P g p) z = iteratedDeriv p (Phi P g) z :=
  (realSeriesValue_eq_of_analytic _ (marked_analyticAt P g p)
    (fun n => (marked_positiveJets P g p hp).coefficient_nonneg n |>.2) z hz).symm

/-- The actual exterior value is the product of the shifted cusp derivatives. -/
theorem realSeriesValue_outsideCuspSeries (D : ComplementaryAllocation) (P : PsiTheory)
    (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) xCritical) :
    realSeriesValue (outsideCuspSeries D P) (x : ℂ) =
      ∏ i ∈ univ.erase D.root,
        iteratedDeriv (D.degree i) (Phi P (D.genus i)) (x : ℂ) /
          (x : ℂ) ^ forcedCusps D i := by
  have hz : ‖(x : ℂ)‖ < xCritical := by
    simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx.1] using hx.2
  let F (i : Fin D.blocks) := cuspSeries P (D.genus i) (D.degree i)
  let S (i : Fin D.blocks) := PowerSeries.mk
    (fun n => PowerSeries.coeff (n + forcedCusps D i) (F i))
  have hs (i : Fin D.blocks) : SeriesSummable (S i) :=
    shift_summable (cuspSeries_summable P _ _ (D.degree_pos i)) _
  change realSeriesValue (∏ i ∈ univ.erase D.root, S i) _ = _
  rw [realSeriesValue_prod _ _ (fun i _ => hs i) _ hz]
  apply Finset.prod_congr rfl
  intro i hi
  apply (eq_div_iff (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hx.1.ne'))).mpr
  calc
    realSeriesValue (S i) (x : ℂ) * (x : ℂ) ^ forcedCusps D i =
        realSeriesValue ((PowerSeries.X : PowerSeries ℝ) ^ forcedCusps D i * S i) (x : ℂ) := by
      rw [realSeriesValue_mul (seriesSummable_X_pow _) (hs i) _ hz,
        realSeriesValue_X_pow, mul_comm]
    _ = realSeriesValue (F i) (x : ℂ) := congrArg (fun A => realSeriesValue A (x : ℂ))
      (cuspSeries_eq_forced_shift D P i).symm
    _ = _ := cuspSeries_value P _ _ (D.degree_pos i) _ hz

/-- The root and forced monomial remain unchanged in the actual (S.6) value. -/
theorem realSeriesValue_sublinearTruncatedSeries (D : ComplementaryAllocation) (P : PsiTheory)
    (r : ℕ) (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) xCritical) :
    realSeriesValue (sublinearTruncatedSeries D P r) (x : ℂ) =
      iteratedDeriv (D.degree D.root) (Phi P (D.genus D.root)) (x : ℂ) *
        ((x : ℂ) ^ outsideForcedCusps D *
          realSeriesValue (keepDegrees (extraCuspThreshold D r) (outsideCuspSeries D P)) (x : ℂ)) := by
  have hz : ‖(x : ℂ)‖ < xCritical := by
    simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx.1] using hx.2
  have htail := (outside_summable D P).keep (extraCuspThreshold D r)
  unfold sublinearTruncatedSeries
  rw [realSeriesValue_mul (cuspSeries_summable P _ _ (D.degree_pos D.root))
    ((seriesSummable_X_pow _).mul htail) _ hz,
    realSeriesValue_mul (seriesSummable_X_pow _) htail _ hz, realSeriesValue_X_pow,
    cuspSeries_value P _ _ (D.degree_pos D.root) _ hz]

/-- The convergent outer-cusp tilt used in the (j<q) sector of Appendix S. -/
theorem realSeriesValue_keepDegrees_le (D : ComplementaryAllocation) (P : PsiTheory)
    (k : ℕ) (x y : ℝ) (hx : 0 < x) (hxy : x ≤ y) (hy : y < xCritical) :
    (realSeriesValue (keepDegrees k (outsideCuspSeries D P)) (x : ℂ)).re ≤
      (x / y) ^ k * (realSeriesValue (outsideCuspSeries D P) (y : ℂ)).re := by
  let F := outsideCuspSeries D P
  have hF := outside_summable D P
  have hypos : 0 < y := hx.trans_le hxy
  have hxc : x < xCritical := hxy.trans_lt hy
  have hnonneg (n : ℕ) : 0 ≤ PowerSeries.coeff n F := by
    apply coeff_prod_nonnegative
    intro i hi j
    simp only [PowerSeries.coeff_mk, cuspSeries]
    exact (marked_positiveJets P _ _ (D.degree_pos i)).coefficient_nonneg _ |>.1
  rw [realSeriesValue_re_of_summable (hF.keep _) x ⟨hx, hxc⟩,
    realSeriesValue_re_of_summable hF y ⟨hypos, hy⟩, ← tsum_mul_left]
  apply Summable.tsum_le_tsum _ (hF.keep _ x ⟨hx, hxc⟩)
    ((hF y ⟨hypos, hy⟩).mul_left ((x / y) ^ k))
  intro n
  rw [keepDegrees, PowerSeries.coeff_mk]
  by_cases hk : k ≤ n
  · rw [ite_eq_left hk]
    have hp : (x / y) ^ n ≤ (x / y) ^ k :=
      pow_le_pow_of_le_one (div_nonneg hx.le hypos.le) ((div_le_one₀ hypos).mpr hxy) hk
    calc
      PowerSeries.coeff n F * x ^ n = PowerSeries.coeff n F * ((x / y) * y) ^ n := by
        rw [div_mul_cancel₀ x hypos.ne']
      _ = (x / y) ^ n * (PowerSeries.coeff n F * y ^ n) := by rw [mul_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hp (mul_nonneg (hnonneg n) (pow_nonneg hypos.le n))
  · rw [ite_eq_right hk, zero_mul]
    exact mul_nonneg (pow_nonneg (div_nonneg hx.le hypos.le) _)
      (mul_nonneg (hnonneg _) (pow_nonneg hypos.le _))

end WP.V5.RootFunctional
