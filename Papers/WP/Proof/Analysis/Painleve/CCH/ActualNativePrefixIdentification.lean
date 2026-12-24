import Papers.WP.Proof.Analysis.Painleve.CCH.ActualPositiveEntrySheetAndPrefixGeometry
import Papers.WP.Proof.Analysis.Painleve.CCH.NativeEnergyLocalFlow

/-! Anchored moving roots and the exact scaled vector field. The algebra does
not identify an arbitrary ODE trajectory with the global actual PI solution. -/
noncomputable section
namespace WP.Analysis.PainlevePositivePrefix
open Complex Set Filter Metric
open PainleveNativeElliptic PainleveNativeEnergy PainleveBorel PainleveNote9FullDomain
open scoped Topology

def prefixRootFactor (q : ℂ) : ℂ := sqrt (1 + q)
def prefixAnchoredRoot (r x B : ℂ) : ℂ := r * prefixRootFactor (B / (x * r ^ 2))

lemma prefixRootFactor_square (q : ℂ) : prefixRootFactor q ^ 2 = 1 + q :=
  Complex.cpow_ofNat_inv_pow _ 2

lemma prefixRootFactor_zero : prefixRootFactor 0 = 1 := by simp [prefixRootFactor]

/-- One fixed neighborhood of 1 chooses the sheet for every small s, without
requiring the moving energy itself to remain in the upper half-plane. -/
lemma prefixRootFactor_continuousAt_zero : ContinuousAt prefixRootFactor 0 :=
  (Complex.continuousAt_sqrt
    (z := 1 + (0 : ℂ)) (Or.inl (by norm_num))).comp
    (by fun_prop : ContinuousAt (fun q : ℂ => 1 + q) 0)

lemma exists_prefix_factor_disk : ∃ η : ℝ, 0 < η ∧ ∀ q : ℂ, ‖q‖ ≤ η →
    (1 / 2 : ℝ) ≤ (prefixRootFactor q).re ∧ ‖prefixRootFactor q‖ ≤ 2 := by
  have hc := prefixRootFactor_continuousAt_zero
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hc (1 / 2) (by norm_num)
  refine ⟨δ / 2, by positivity, ?_⟩
  intro q hq
  have hdist : dist q 0 < δ := by
    simpa only [dist_zero_right] using hq.trans_lt (by linarith : δ / 2 < δ)
  have hh := (hball hdist).le
  rw [prefixRootFactor_zero, dist_eq_norm] at hh
  have hre := (abs_le.mp ((Complex.abs_re_le_norm (prefixRootFactor q - 1)).trans hh)).1
  have hn := norm_add_le (prefixRootFactor q - 1) (1 : ℂ)
  rw [sub_add_cancel, norm_one] at hn
  simp only [Complex.sub_re, Complex.one_re] at hre
  exact ⟨by linarith, by linarith⟩

lemma prefixAnchoredRoot_zero (r x : ℂ) : prefixAnchoredRoot r x 0 = r := by
  simp [prefixAnchoredRoot, prefixRootFactor_zero]

lemma prefixAnchoredRoot_square {r x : ℂ} (hr : r ≠ 0) (hx : x ≠ 0) (B : ℂ) :
    prefixAnchoredRoot r x B ^ 2 = r ^ 2 + B / x := by
  rw [prefixAnchoredRoot, mul_pow, prefixRootFactor_square]
  field_simp

lemma prefixAnchoredRoot_norm_lower {r x B : ℂ}
    (hq : (1 / 2 : ℝ) ≤ (prefixRootFactor (B / (x * r ^ 2))).re) :
    ‖r‖ / 2 ≤ ‖prefixAnchoredRoot r x B‖ := by
  rw [prefixAnchoredRoot, norm_mul]
  have hh : 1 / 2 ≤ ‖prefixRootFactor (B / (x * r ^ 2))‖ :=
    hq.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))
  nlinarith [norm_nonneg r]

lemma prefixAnchoredRoot_sum_norm_lower {r x B C : ℂ}
    (hB : (1 / 2 : ℝ) ≤ (prefixRootFactor (B / (x * r ^ 2))).re)
    (hC : (1 / 2 : ℝ) ≤ (prefixRootFactor (C / (x * r ^ 2))).re) :
    ‖r‖ ≤ ‖prefixAnchoredRoot r x B + prefixAnchoredRoot r x C‖ := by
  have hh : 1 ≤ ‖prefixRootFactor (B / (x * r ^ 2)) +
      prefixRootFactor (C / (x * r ^ 2))‖ := by
    have he := (le_abs_self (prefixRootFactor (B / (x * r ^ 2)) +
      prefixRootFactor (C / (x * r ^ 2))).re).trans (Complex.abs_re_le_norm _)
    simp only [Complex.add_re] at he
    linarith
  simp only [prefixAnchoredRoot, ← mul_add, norm_mul]
  nlinarith [norm_nonneg r]

/-- This bound is O(1/|x|) with no inverse power of the initial energy s. -/
lemma prefixAnchoredRoot_lipschitz {r x B C : ℂ} (hr : r ≠ 0) (hx : x ≠ 0)
    (hB : (1 / 2 : ℝ) ≤ (prefixRootFactor (B / (x * r ^ 2))).re)
    (hC : (1 / 2 : ℝ) ≤ (prefixRootFactor (C / (x * r ^ 2))).re) :
    ‖prefixAnchoredRoot r x B - prefixAnchoredRoot r x C‖ ≤
      ‖B - C‖ / (‖x‖ * ‖r‖) := by
  have hs : (prefixAnchoredRoot r x B - prefixAnchoredRoot r x C) *
      (prefixAnchoredRoot r x B + prefixAnchoredRoot r x C) = (B - C) / x := by
    linear_combination prefixAnchoredRoot_square hr hx B -
      prefixAnchoredRoot_square hr hx C
  have hn := congrArg norm hs
  rw [norm_mul, norm_div] at hn
  have hm := mul_le_mul_of_nonneg_left (prefixAnchoredRoot_sum_norm_lower hB hC)
    (norm_nonneg (prefixAnchoredRoot r x B - prefixAnchoredRoot r x C))
  rw [hn] at hm
  apply (le_div_iff₀ (mul_pos (norm_pos_iff.mpr hx) (norm_pos_iff.mpr hr))).mpr
  have hm' := (le_div_iff₀ (norm_pos_iff.mpr hx)).mp hm
  nlinarith [hm']

/-- A single scaled-state radius works for every small initial energy,
including s approaching zero. This supplies the moving-root tube, not the
whole vector-field self-map or an actual global continuation. -/
theorem exists_uniform_prefix_root_tube : ∃ η : ℝ, 0 < η ∧
    ∀ (R : ℝ), 0 ≤ R → ∀ (i : Fin 3) (s x : ℂ), ‖s‖ ≤ 1 / 200 →
      400 * R / η + 1 ≤ ‖x‖ → ∀ (t : ℝ), t ∈ Icc (0 : ℝ) 1 →
        ∀ B : ℂ, ‖B‖ ≤ R →
          ‖B / (x * prefixReferenceRoot i s t ^ 2)‖ ≤ η ∧
          (1 / 40 : ℝ) ≤ ‖prefixAnchoredRoot (prefixReferenceRoot i s t) x B‖ ∧
          ‖prefixAnchoredRoot (prefixReferenceRoot i s t) x B‖ ≤
            2 * ‖prefixReferenceRoot i s t‖ := by
  obtain ⟨η, hη, hηbound⟩ := exists_prefix_factor_disk
  refine ⟨η, hη, ?_⟩
  intro R hR i s x hs hx t ht B hB
  have hr := prefix_reference_norm_lower i hs ht
  have hrs : (1 / 400 : ℝ) ≤ ‖prefixReferenceRoot i s t‖ ^ 2 := by nlinarith
  have hx0 : 0 < ‖x‖ := by
    have hq : 0 ≤ 400 * R / η := div_nonneg (by positivity) hη.le
    linarith
  have hm : R ≤ η * ‖x‖ / 400 := by
    have hdiv : 400 * R / η ≤ ‖x‖ := by linarith
    have hh := (div_le_iff₀ hη).mp hdiv
    nlinarith
  have hden : ‖x‖ / 400 ≤ ‖x‖ * ‖prefixReferenceRoot i s t‖ ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hrs hx0.le]
  have hden0 : 0 < ‖x‖ * ‖prefixReferenceRoot i s t‖ ^ 2 := by
    positivity
  have hq : ‖B / (x * prefixReferenceRoot i s t ^ 2)‖ ≤ η := by
    rw [norm_div, norm_mul, norm_pow]
    apply (div_le_iff₀ hden0).mpr
    have hh := mul_le_mul_of_nonneg_left hden hη.le
    nlinarith
  have hf := hηbound _ hq
  refine ⟨hq, ?_, ?_⟩
  · have hh := prefixAnchoredRoot_norm_lower hf.1
    linarith
  · rw [prefixAnchoredRoot, norm_mul]
    nlinarith [mul_le_mul_of_nonneg_left hf.2 (norm_nonneg (prefixReferenceRoot i s t))]

/-- Actual nonautonomous field in the scaled coordinates A=X-x0,
B=x0(S-s0); the positive 784/(625 X^4) forcing is retained. -/
def prefixScaledField (γv r x : ℂ) (AB : PrefixState) : PrefixState :=
  ![γv / prefixAnchoredRoot r x (AB 1),
    γv * (-2 * prefixAnchoredRoot r x (AB 1) * x / (x + AB 0) +
      (784 / 625 : ℂ) * x / (x + AB 0) ^ 4)]

lemma prefixScaledField_time (γv r x : ℂ) (AB : PrefixState) :
    prefixScaledField γv r x AB 0 = γv / prefixAnchoredRoot r x (AB 1) := rfl

lemma prefixScaledField_energy {γv r x : ℂ} (hx : x ≠ 0) (AB : PrefixState) :
    prefixScaledField γv r x AB 1 / x =
      γv * (-2 * prefixAnchoredRoot r x (AB 1) / (x + AB 0) +
        (784 / 625 : ℂ) / (x + AB 0) ^ 4) := by
  simp only [prefixScaledField, Matrix.cons_val_one, Matrix.cons_val_zero]
  field_simp

lemma prefixAnchoredRoot_actual_cubic (i : Fin 3) {s x : ℂ}
    (hx : x ≠ 0) (hs : ‖s‖ ≤ 1 / 200) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (B : ℂ) :
    prefixAnchoredRoot (prefixReferenceRoot i s t) x B ^ 2 =
      nativeCubic (prefixCoordinate i t) (s + B / x) := by
  have hr : prefixReferenceRoot i s t ≠ 0 :=
    norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (prefix_reference_norm_lower i hs ht))
  rw [prefixAnchoredRoot_square hr hx B, prefix_reference_square]
  unfold nativeCubic
  ring

end WP.Analysis.PainlevePositivePrefix
