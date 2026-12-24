import Papers.WP.Proof.Analysis.Painleve.CCH.NativeSmallFullAsymptotic
import Papers.WP.Proof.Analysis.Painleve.CCH.NativeParameterDuhamel

/-! The literal same-side canonical difference. The exact linear equation and
all algebraic decay are obtained from the original NativeSmall hypotheses. -/
noncomputable section
namespace WP.Analysis.PainleveNativeStable
open WP.External.PainleveAnalytic PainleveBorel PainleveNativeAsymptotic
open Filter Set
open scoped Topology

def nativeDelta (s : Side) (h : ℂ → ℂ) (z : ℂ) : ℂ :=
  h z - actualNativeSolution s z

def nativePotential (s : Side) (h : ℂ → ℂ) (z : ℂ) : ℂ :=
  (h z + actualNativeSolution s z) / 2 - 1 / (4 * z ^ 2)

lemma nativeDelta_cone_analytic (s : Side) (h : ℂ → ℂ) (hn : NativeSmall s h) :
    ConeAnalytic (nativeDelta s h) :=
  (nativeSmall_cone_analytic s h hn).sub
    (nativeSmall_cone_analytic s (actualNativeSolution s) (actualNativeSolution_nativeSmall s))

lemma nativeDelta_derivative_flat (s : Side) (h : ℂ → ℂ) (hn : NativeSmall s h)
    (m j : ℕ) : ConeDecay (m + j) (iteratedDeriv j (nativeDelta s h)) :=
  nativeSmall_difference_derivative_flat s s h (actualNativeSolution s) hn
    (actualNativeSolution_nativeSmall s) m j

/-- The exact original difference equation, including its sign and potential. -/
theorem nativeDelta_cone_equation (s : Side) (h : ℂ → ℂ) (hn : NativeSmall s h) :
    ∀ c : ℝ, 0 < c → c < 1 → ∃ R : ℝ, 0 < R ∧ ∀ z : ℂ,
      R ≤ ‖z‖ → c * ‖z‖ ≤ z.re →
      AnalyticAt ℂ (nativeDelta s h) z ∧
      deriv (deriv (nativeDelta s h)) z + deriv (nativeDelta s h) z / z -
        (1 + (h z + actualNativeSolution s z) / 2) * nativeDelta s h z = 0 := by
  intro c hc hc1
  obtain ⟨R,hR,hh⟩ := nativeSmall_cone_data s h hn c hc hc1
  obtain ⟨S,_hS,hg⟩ := nativeSmall_cone_data s (actualNativeSolution s)
    (actualNativeSolution_nativeSmall s) c hc hc1
  refine ⟨max R S,lt_max_of_lt_left hR,?_⟩
  intro z hz hcone
  obtain ⟨ha,he⟩ := hh z ((le_max_left _ _).trans hz) hcone
  obtain ⟨ga,ge⟩ := hg z ((le_max_right _ _).trans hz) hcone
  refine ⟨ha.sub ga,?_⟩
  have hd := native_difference_equation h (actualNativeSolution s) z ha ga he ge
  simp only [iteratedDeriv_succ, iteratedDeriv_zero] at hd
  change deriv (deriv (fun w => h w - actualNativeSolution s w)) z +
    deriv (fun w => h w - actualNativeSolution s w) z / z -
    (1 + (h z + actualNativeSolution s z) / 2) * (h z - actualNativeSolution s z) = 0
  linear_combination -hd

lemma real_mem_slitPlane {t : ℝ} (ht : 0 < t) : (t : ℂ) ∈ Complex.slitPlane := by
  exact Or.inl ht

/-- Original analytic data and exact difference ODE on a genuine real tail. -/
theorem nativeDelta_real_equation (s : Side) (h : ℂ → ℂ) (hn : NativeSmall s h) :
    ∃ R : ℝ, 1 < R ∧ ∀ t : ℝ, R ≤ t →
      AnalyticAt ℂ (nativeDelta s h) (t : ℂ) ∧
      deriv (deriv (nativeDelta s h)) (t : ℂ) +
        deriv (nativeDelta s h) (t : ℂ) / (t : ℂ) -
        (1 + (h (t : ℂ) + actualNativeSolution s (t : ℂ)) / 2) *
          nativeDelta s h (t : ℂ) = 0 := by
  obtain ⟨R,hR,hb⟩ := nativeDelta_cone_equation s h hn (1 / 2) (by norm_num) (by norm_num)
  refine ⟨max R 2,lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) (le_max_right _ _),?_⟩
  intro t ht
  have ht0 : 0 ≤ t := by have := (le_max_right R 2).trans ht; linarith
  apply hb (t : ℂ)
  · simpa only [Complex.norm_of_nonneg ht0] using (le_max_left R 2).trans ht
  · simp only [Complex.norm_of_nonneg ht0, Complex.ofReal_re]
    linarith

lemma ConeDecay.real_tail {m : ℕ} {f : ℂ → ℂ} (hf : ConeDecay m f) :
    ∃ C R : ℝ, 0 < C ∧ 1 < R ∧ ∀ t : ℝ, R ≤ t → ‖f (t : ℂ)‖ ≤ C / t ^ m := by
  obtain ⟨C,R,hC,_hR,hb⟩ := hf (1 / 2) (by norm_num) (by norm_num)
  refine ⟨C,max R 2,hC,lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) (le_max_right _ _),?_⟩
  intro t ht
  have ht0 : 0 ≤ t := by have := (le_max_right R 2).trans ht; linarith
  have hh := hb (t : ℂ) (by simpa only [Complex.norm_of_nonneg ht0]
    using (le_max_left R 2).trans ht) (by
      simp only [Complex.norm_of_nonneg ht0, Complex.ofReal_re]; linarith)
  simpa only [Complex.norm_of_nonneg ht0] using hh

end WP.Analysis.PainleveNativeStable
