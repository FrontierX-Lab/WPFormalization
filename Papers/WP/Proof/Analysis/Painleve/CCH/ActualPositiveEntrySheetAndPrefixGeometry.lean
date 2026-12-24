import Papers.WP.Proof.Analysis.Painleve.CCH.Note9PositiveBasedLift
import Papers.WP.Proof.Analysis.Painleve.CCH.ActualEntranceAssumption24
import Papers.WP.Proof.Analysis.Painleve.CCH.UniformNoncriticalPieceVolterra

/-! The actual positive entrance sheet and the first three noncritical pieces
of the same based loop. No moving return is inferred from static periods. -/
noncomputable section
namespace WP.Analysis.PainlevePositivePrefix
open Complex Set Filter Metric
open PainleveBorel PainleveNativeEnergy PainleveEntranceEnergy PainleveEntranceSequence
open PainleveLogEntrance PainleveNativeElliptic PainleveNativeLowerContour
open PainleveNativeNote9Graph PainleveNativeExpandedLower PainleveNote9FullDomain
open scoped Topology

def prefixIndex (i : Fin 3) : Fin 7 := ⟨i.val, by omega⟩
def prefixCoordinate (i : Fin 3) (t : ℝ) : ℂ := positivePieceCoordinate (prefixIndex i) t
def prefixVelocity (i : Fin 3) (t : ℝ) : ℂ := positivePieceVelocity (prefixIndex i) t
def prefixReferenceRoot (i : Fin 3) (s : ℂ) (t : ℝ) : ℂ :=
  positivePieceRoot (prefixIndex i) s t

lemma prefixCoordinate_hasDerivAt (i : Fin 3) (t : ℝ) :
    HasDerivAt (prefixCoordinate i) (prefixVelocity i t) t :=
  positivePieceCoordinate_hasDerivAt (prefixIndex i) t

lemma prefixCoordinate_zero (t : ℝ) : prefixCoordinate 0 t = (-4 - 2 * (t : ℂ)) := by
  change note9Point 0 1 (1 - t) = _
  norm_num [note9Point, note9Real, note9Height, note9X, note9Y]
  ring

lemma prefixCoordinate_one (t : ℝ) : prefixCoordinate 1 t = expandedArc 1 (1 - t) := rfl
lemma prefixCoordinate_two (t : ℝ) : prefixCoordinate 2 t = note9Point 5 1 (1 - t) := rfl

lemma prefix_cubic_factor (u : ℂ) : nativeCubic u 0 = u ^ 2 * (u + 3) / 3 := by
  unfold nativeCubic
  ring

/-- A fixed positive bound survives s=0, unlike the critical fourth piece. -/
lemma prefix_cubic_norm_lower (i : Fin 3) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (1 / 100 : ℝ) ≤ ‖nativeCubic (prefixCoordinate i t) 0‖ := by
  fin_cases i
  · change (1 / 100 : ℝ) ≤ ‖nativeCubic (prefixCoordinate 0 t) 0‖
    rw [prefixCoordinate_zero, prefix_cubic_factor, norm_div, norm_mul, norm_pow]
    have h1 : 4 ≤ ‖(-4 - 2 * (t : ℂ))‖ := by
      have hh := Complex.abs_re_le_norm (-4 - 2 * (t : ℂ))
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re,
        Complex.ofReal_im, mul_zero, sub_zero] at hh
      norm_num at hh
      have ha : |(-4 - 2 * t : ℝ)| = 4 + 2 * t := by
        rw [abs_of_nonpos (by linarith [ht.1])]
        ring
      rw [ha] at hh
      linarith [ht.1]
    have h2 : 1 ≤ ‖(-4 - 2 * (t : ℂ)) + 3‖ := by
      have hh := Complex.abs_re_le_norm ((-4 - 2 * (t : ℂ)) + 3)
      have hr : ((-4 - 2 * (t : ℂ)) + 3).re = -1 - 2 * t := by simp; ring
      rw [hr, abs_of_nonpos (by linarith [ht.1])] at hh
      linarith [ht.1]
    norm_num only [Complex.norm_ofNat]
    nlinarith [sq_nonneg ‖(-4 - 2 * (t : ℂ))‖,
      mul_le_mul_of_nonneg_left h2 (sq_nonneg ‖(-4 - 2 * (t : ℂ))‖)]
  · change (1 / 100 : ℝ) ≤ ‖nativeCubic (prefixCoordinate 1 t) 0‖
    rw [prefixCoordinate_one]
    linarith [terminal_cubic_norm_lower (1 - t)]
  · change (1 / 100 : ℝ) ≤ ‖nativeCubic (prefixCoordinate 2 t) 0‖
    rw [prefixCoordinate_two]
    have hx := note9Real_mem (5 : Fin 6)
      (show 1 - t ∈ Icc (0 : ℝ) 1 by constructor <;> linarith [ht.1, ht.2])
    have hreal : (1 / 3 : ℝ) ≤ note9Real 5 (1 - t) := by
      simpa [note9X] using hx.1
    have hre : (note9Point 5 1 (1 - t)).re = note9Real 5 (1 - t) := by
      simp [note9Point]
    have h1 : 1 / 3 ≤ ‖note9Point 5 1 (1 - t)‖ := by
      have hh := le_abs_self (note9Real 5 (1 - t))
      rw [← hre] at hh hreal
      exact hreal.trans (hh.trans (Complex.abs_re_le_norm _))
    have h2 : 10 / 3 ≤ ‖note9Point 5 1 (1 - t) + 3‖ := by
      have hh := le_abs_self ((note9Point 5 1 (1 - t) + 3).re)
      have hr : (note9Point 5 1 (1 - t) + 3).re = note9Real 5 (1 - t) + 3 := by
        simp [hre]
      have hu := hh.trans (Complex.abs_re_le_norm _)
      rw [hr] at hu
      linarith
    rw [prefix_cubic_factor, norm_div, norm_mul, norm_pow]
    norm_num only [Complex.norm_ofNat]
    nlinarith [sq_nonneg (‖note9Point 5 1 (1 - t)‖ - 1 / 3),
      mul_le_mul_of_nonneg_left h2 (sq_nonneg ‖note9Point 5 1 (1 - t)‖)]

lemma prefix_reference_square (i : Fin 3) (s : ℂ) (t : ℝ) :
    prefixReferenceRoot i s t ^ 2 = nativeCubic (prefixCoordinate i t) s :=
  positivePieceRoot_square (prefixIndex i) s t

lemma prefix_reference_norm_lower (i : Fin 3) {s : ℂ} (hs : ‖s‖ ≤ 1 / 200)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (1 / 20 : ℝ) ≤ ‖prefixReferenceRoot i s t‖ := by
  have he : nativeCubic (prefixCoordinate i t) s =
      nativeCubic (prefixCoordinate i t) 0 + s := by unfold nativeCubic; ring
  have hh := norm_sub_norm_le (nativeCubic (prefixCoordinate i t) 0) (-s)
  rw [norm_neg, sub_neg_eq_add, ← he] at hh
  have hp : ‖nativeCubic (prefixCoordinate i t) s‖ = ‖prefixReferenceRoot i s t‖ ^ 2 := by
    rw [← prefix_reference_square i s t, norm_pow]
  rw [hp] at hh
  have hl := prefix_cubic_norm_lower i ht
  nlinarith [norm_nonneg (prefixReferenceRoot i s t)]

lemma actual_positive_entrance_sheet {x : ℂ}
    (hh : actualNativeSolution .upper x = -4)
    (hs : 0 < (actualNativeEnergy .upper x).im)
    (hv : 0 < (deriv (actualNativeSolution .upper) x).im) :
    deriv (actualNativeSolution .upper) x =
      prefixReferenceRoot 0 (actualNativeEnergy .upper x) 0 := by
  have hcurve := nativeEnergy_curve (actualNativeSolution .upper) x
  change _ = _ + _ + actualNativeEnergy .upper x at hcurve
  rw [hh] at hcurve
  have hsq : deriv (actualNativeSolution .upper) x ^ 2 =
      actualNativeEnergy .upper x - 16 / 3 := by linear_combination hcurve
  have him := congrArg Complex.im hsq
  norm_num [pow_two, Complex.mul_im] at him
  have hr : 0 ≤ (deriv (actualNativeSolution .upper) x).re := by nlinarith
  change _ = positivePieceRoot 0 (actualNativeEnergy .upper x) 0
  rw [positive_base_root, ← hsq, lowerSqrt_square_upper_quadrant hr hv.le]

/-- A genuine no-input producer: same original entrance sequence, with its
positive based sheet and parameters approaching zero in the full domain. -/
theorem exists_actual_positive_prefix_initial_data :
    ∃ w x : ℕ → ℂ, ∃ N : ℕ,
      (∀ n, x n = windowPoint n (w n)) ∧ Tendsto w atTop (𝓝 entryCenter) ∧
      Tendsto (fun n => ‖x n‖) atTop atTop ∧
      Tendsto (fun n => actualNativeEnergy .upper (x n)) atTop (𝓝 0) ∧
      ∀ n, N ≤ n → AnalyticAt ℂ (actualNativeSolution .upper) (x n) ∧
        actualNativeSolution .upper (x n) = -4 ∧
        actualNativeEnergy .upper (x n) ∈ note9FullDomain ∧
        deriv (actualNativeSolution .upper) (x n) =
          prefixReferenceRoot 0 (actualNativeEnergy .upper (x n)) 0 ∧ (x n).im < 0 ∧
        0 < (deriv (actualNativeSolution .upper) (x n)).im := by
  obtain ⟨w, x, N₀, hx, _, hroot, hw, hd, hnorm, _, _, h24⟩ :=
    exists_actual_entrance_assumption24
  have hs0 : Tendsto (fun n => actualNativeEnergy .upper (x n)) atTop (𝓝 0) := by
    have he := (hd.pow 2).add_const (16 / 3 : ℂ)
    have hh : entranceSlope ^ 2 + (16 / 3 : ℂ) = 0 := by rw [entranceSlope_sq]; ring
    rw [hh] at he
    apply he.congr'
    filter_upwards [eventually_ge_atTop N₀] with n hn
    unfold actualNativeEnergy nativeEnergy nativeEnergyPolynomial
    rw [(hroot n hn).2]
    ring
  have hv : ∀ᶠ n in atTop, 0 < (deriv (actualNativeSolution .upper) (x n)).im := by
    have hc : 0 < entranceSlope.im := by
      simp [entranceSlope, Complex.div_im]
    exact (Complex.continuous_im.continuousAt.tendsto.comp hd).eventually_const_lt hc
  have hs : ∀ᶠ n in atTop, ‖actualNativeEnergy .upper (x n)‖ < 21 / 4 :=
    (hs0.norm.eventually_lt_const (by norm_num : ‖(0 : ℂ)‖ < 21 / 4))
  obtain ⟨N₁, _, hN₁⟩ := h24 1 (by norm_num)
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (hv.and hs)
  refine ⟨w, x, max N₀ (max N₁ N₂), hx, hw, hnorm, hs0, ?_⟩
  intro n hn
  have hn₀ : N₀ ≤ n := (le_max_left _ _).trans hn
  have hn₁ : N₁ ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hn₂ : N₂ ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  have hpos := (hN₁ n hn₁).2.2.2.1
  exact ⟨(hroot n hn₀).1, (hroot n hn₀).2, ⟨hpos, (hN₂ n hn₂).2⟩,
    actual_positive_entrance_sheet (hroot n hn₀).2 hpos (hN₂ n hn₂).1,
    (hN₁ n hn₁).2.1, (hN₂ n hn₂).1⟩

end WP.Analysis.PainlevePositivePrefix
