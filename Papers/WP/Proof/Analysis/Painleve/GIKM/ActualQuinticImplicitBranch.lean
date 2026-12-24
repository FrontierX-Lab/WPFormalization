import Papers.WP.Proof.Analysis.AnalyticImplicitScalar
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualInfinityTailGauge

/-! An actual analytic branch of h^5+e*h=1 at (e,h)=(0,1), via the proved scalar IFT. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace WP.Analysis.PainlevePhaseInverseActual
open Complex Set Filter Metric
open PainleveKapaevActual PainleveSpectralActual PainleveSpectralParameter PainleveInfinityActual
open scoped Topology Matrix.Norms.Elementwise

def quinticEquation (p : ℂ × ℂ) : ℂ := p.2 ^ 5 + p.1 * p.2 - 1

lemma quinticEquation_analytic (p : ℂ × ℂ) : AnalyticAt ℂ quinticEquation p := by
  unfold quinticEquation
  exact ((analyticAt_snd.pow 5).add (analyticAt_fst.mul analyticAt_snd)).sub analyticAt_const

lemma quinticEquation_partial_ne_zero :
    (fderiv ℂ quinticEquation (0, 1) ∘L ContinuousLinearMap.inr ℂ ℂ ℂ) 1 ≠ 0 := by
  have hD := (quinticEquation_analytic (0, 1)).differentiableAt.hasFDerivAt.comp 1
    (ContinuousLinearMap.inr ℂ ℂ ℂ).hasFDerivAt
  have h5 : HasDerivAt (fun h : ℂ => quinticEquation (0, h)) 5 1 := by
    convert! ((hasDerivAt_id (1 : ℂ)).pow 5).sub_const 1 using 1 <;> simp [quinticEquation]
  have he := hD.hasDerivAt.unique h5
  rw [he]
  norm_num

lemma exists_quintic_implicit_branch :
    ∃ h : ℂ → ℂ, AnalyticAt ℂ h 0 ∧ h 0 = 1 ∧
      ∀ᶠ e in 𝓝 0, (h e) ^ 5 + e * h e = 1 := by
  have hInv := complex_clm_isInvertible_of_apply_one_ne_zero _
    quinticEquation_partial_ne_zero
  obtain ⟨h, ha, h0, he, _hu, _hd⟩ := exists_analytic_implicit_scalar quinticEquation
    (0, 1) (quinticEquation_analytic (0, 1)) hInv
  refine ⟨h, ha, h0, he.mono ?_⟩
  intro e he
  simpa only [quinticEquation, zero_mul, add_zero, one_pow, sub_self, sub_eq_zero] using he

def quinticBranch : ℂ → ℂ := Classical.choose exists_quintic_implicit_branch

lemma quinticBranch_analytic_zero : AnalyticAt ℂ quinticBranch 0 :=
  (Classical.choose_spec exists_quintic_implicit_branch).1

lemma quinticBranch_zero : quinticBranch 0 = 1 :=
  (Classical.choose_spec exists_quintic_implicit_branch).2.1

lemma quinticBranch_equation_eventually :
    ∀ᶠ e in 𝓝 0, (quinticBranch e) ^ 5 + e * quinticBranch e = 1 :=
  (Classical.choose_spec exists_quintic_implicit_branch).2.2

lemma exists_quintic_branch_radius :
    ∃ d : ℝ, 0 < d ∧ ∀ e : ℂ, ‖e‖ < d →
      AnalyticAt ℂ quinticBranch e ∧
      (quinticBranch e) ^ 5 + e * quinticBranch e = 1 ∧ ‖quinticBranch e - 1‖ < 1 / 8 := by
  have hCont := quinticBranch_analytic_zero.continuousAt
  change Tendsto quinticBranch (𝓝 0) (𝓝 (quinticBranch 0)) at hCont
  rw [quinticBranch_zero] at hCont
  have hClose : ∀ᶠ e in 𝓝 0, ‖quinticBranch e - 1‖ < 1 / 8 := by
    simpa only [mem_ball, dist_eq_norm] using
      hCont.eventually (ball_mem_nhds (1 : ℂ) (by norm_num : (0 : ℝ) < 1 / 8))
  have hAll := quinticBranch_analytic_zero.eventually_analyticAt.and
    (quinticBranch_equation_eventually.and hClose)
  obtain ⟨d, hd, hs⟩ := Metric.mem_nhds_iff.mp hAll
  exact ⟨d, hd, fun e he => hs (by simpa only [mem_ball, dist_zero_right] using he)⟩

def quinticBranchRadius : ℝ := Classical.choose exists_quintic_branch_radius

lemma quinticBranchRadius_pos : 0 < quinticBranchRadius :=
  (Classical.choose_spec exists_quintic_branch_radius).1

lemma quinticBranch_spec {e : ℂ} (he : ‖e‖ < quinticBranchRadius) :
    AnalyticAt ℂ quinticBranch e ∧ (quinticBranch e) ^ 5 + e * quinticBranch e = 1 ∧
      ‖quinticBranch e - 1‖ < 1 / 8 :=
  (Classical.choose_spec exists_quintic_branch_radius).2 e he

lemma quinticBranch_norm_bounds {e : ℂ} (he : ‖e‖ < quinticBranchRadius) :
    7 / 8 ≤ ‖quinticBranch e‖ ∧ ‖quinticBranch e‖ ≤ 9 / 8 := by
  have hh := (quinticBranch_spec he).2.2
  have hlow := norm_sub_norm_le (1 : ℂ) (quinticBranch e)
  rw [norm_one, norm_sub_rev] at hlow
  have hu : ‖quinticBranch e‖ ≤ ‖quinticBranch e - 1‖ + 1 := by
    calc
      _ = ‖(quinticBranch e - 1) + 1‖ := by congr 1; ring
      _ ≤ _ := by simpa only [norm_one] using norm_add_le (quinticBranch e - 1) (1 : ℂ)
  constructor <;> linarith

end WP.Analysis.PainlevePhaseInverseActual
