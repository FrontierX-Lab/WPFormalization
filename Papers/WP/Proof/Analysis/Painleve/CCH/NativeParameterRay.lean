import Papers.WP.Proof.External.PainleveAnalyticDefinitions

/-! Actual eventual ray data from every original NativeSmall. No limit is assumed. -/
noncomputable section
namespace WP.Analysis.PainleveNativeParameter
open Set Filter
open scoped Topology
open WP.External.PainleveAnalytic

/-- The original selected anti-Stokes direction. -/
def selectedAngle (s : Side) : ℝ := sideSign s * Real.pi / 2

def selectedPhase (s : Side) : ℂ := Complex.exp (Complex.I * (selectedAngle s : ℂ))

lemma sideSign_sq (s : Side) : sideSign s * sideSign s = 1 := by
  cases s <;> norm_num [sideSign]

lemma selectedAngle_abs (s : Side) : |selectedAngle s| = Real.pi / 2 := by
  have hs : |sideSign s| = 1 := by cases s <;> norm_num [sideSign]
  simp [selectedAngle, abs_div, abs_mul, hs, abs_of_pos Real.pi_pos]

/-- Strict interior right-sector decay never directly applies to this angle. -/
lemma selectedAngle_not_right_decay_angle (s : Side) {ε : ℝ} (hε : 0 < ε) :
    ¬ |selectedAngle s| ≤ Real.pi / 2 - ε := by
  rw [selectedAngle_abs]
  linarith

lemma selectedRay_mem_nativeDomain (s : Side) {R t : ℝ} (ht : R < t) :
    ray (selectedAngle s) t ∈ nativeDomain s (Real.pi / 8) R := by
  refine ⟨t, selectedAngle s, ht, ?_, ?_, rfl⟩
  all_goals cases s <;> norm_num [selectedAngle, sideSign] <;> linarith [Real.pi_pos]

lemma selectedPhase_norm (s : Side) : ‖selectedPhase s‖ = 1 := by
  rw [selectedPhase, Complex.norm_exp]
  simp

lemma selectedRay_norm (s : Side) {t : ℝ} (ht : 0 ≤ t) :
    ‖ray (selectedAngle s) t‖ = t := by
  rw [ray, norm_mul, Complex.norm_of_nonneg ht]
  change t * ‖selectedPhase s‖ = t
  rw [selectedPhase_norm, mul_one]

lemma selectedRay_mem_slitPlane (s : Side) {t : ℝ} (ht : 0 < t) :
    ray (selectedAngle s) t ∈ Complex.slitPlane := by
  right
  cases s <;>
    simpa [ray, selectedAngle, sideSign, Complex.exp_im, Complex.mul_im, neg_div] using ht.ne'

/-- Actual analyticity and exact scalar PI(6), for all original NativeSmall functions. -/
theorem nativeSmall_selected_ray_data (s : Side) (h : ℂ → ℂ) (hn : NativeSmall s h) :
    ∃ R : ℝ, 1 < R ∧ ∀ t : ℝ, R < t →
      1 < ‖ray (selectedAngle s) t‖ ∧
      AnalyticAt ℂ h (ray (selectedAngle s) t) ∧
      deriv (deriv h) (ray (selectedAngle s) t) +
        deriv h (ray (selectedAngle s) t) / ray (selectedAngle s) t -
        h (ray (selectedAngle s) t) - (h (ray (selectedAngle s) t)) ^ 2 / 2 -
        (392 / 625 : ℂ) / (ray (selectedAngle s) t) ^ 4 = 0 := by
  have hε : (0 : ℝ) < Real.pi / 8 := by positivity
  have hεπ : Real.pi / 8 < Real.pi / 4 := by linarith [Real.pi_pos]
  obtain ⟨R, hR, ha⟩ := hn.analytic (Real.pi / 8) hε hεπ
  refine ⟨max R 2, lt_max_of_lt_right (by norm_num), ?_⟩
  intro t ht
  have htR : R < t := (le_max_left R 2).trans_lt ht
  have ht1 : 1 < t := (lt_max_of_lt_right (by norm_num : (1 : ℝ) < 2)).trans ht
  have hm := selectedRay_mem_nativeDomain s htR
  have hh := ha _ hm
  refine ⟨by rw [selectedRay_norm s (by linarith)]; exact ht1, hh, ?_⟩
  exact hn.ode _ ⟨Real.pi / 8, R, hε, hεπ, hR, hm⟩ hh

/-- Composition with the literal ray uses the correct complex phase, for either side. -/
lemma hasDerivAt_selected_ray {f : ℂ → ℂ} {f' : ℂ} (s : Side) (t : ℝ)
    (hf : HasDerivAt f f' (ray (selectedAngle s) t)) :
    HasDerivAt (fun u : ℝ => f (ray (selectedAngle s) u))
      (f' * selectedPhase s) t := by
  have hi := (hasDerivAt_id (t : ℂ)).mul_const (selectedPhase s)
  simpa only [ray, selectedPhase, Function.comp_def, mul_one, one_mul, id_eq] using
    (hf.comp (t : ℂ) hi).comp_ofReal

end WP.Analysis.PainleveNativeParameter
