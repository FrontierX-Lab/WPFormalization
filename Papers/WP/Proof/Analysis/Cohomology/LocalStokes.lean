import Papers.WP.Proof.Analysis.Cohomology.ChartPartition
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-! Genuine integration by parts for smooth one-forms on the complex plane,
weighted by a smooth compactly supported cutoff. -/
noncomputable section
namespace WP.Geometry.ProjectiveStokes
open SmoothForms MeasureTheory
open scoped ContDiff

def oneFormComponent (a : smoothForms ℂ ℂ 1) (v : ℂ) (z : ℂ) : ℂ :=
  a.val z (fun _ => v)

theorem oneFormComponent_smooth (a : smoothForms ℂ ℂ 1) (v : ℂ) :
    ContDiff ℝ ∞ (oneFormComponent a v) :=
  (ContinuousAlternatingMap.apply ℝ ℂ ℂ (fun _ : Fin 1 => v)).contDiff (n := ∞) |>.comp
    (smooth ℂ ℂ a)

theorem extDeriv_oneForm_basis (a : smoothForms ℂ ℂ 1) (z : ℂ) :
    extDeriv a.val z ![1, Complex.I] =
      fderiv ℝ (oneFormComponent a Complex.I) z 1 -
        fderiv ℝ (oneFormComponent a 1) z Complex.I := by
  rw [extDeriv_apply ((smooth ℂ ℂ a).differentiable (by simp)).differentiableAt]
  rw [Fin.sum_univ_two]
  have h0 : (fun x => a.val x ((0 : Fin 2).removeNth ![1, Complex.I])) =
      oneFormComponent a Complex.I := by
    funext x
    apply congrArg (a.val x)
    funext k
    fin_cases k
    rfl
  have h1 : (fun x => a.val x ((1 : Fin 2).removeNth ![1, Complex.I])) =
      oneFormComponent a 1 := by
    funext x
    apply congrArg (a.val x)
    funext k
    fin_cases k
    rfl
  rw [h0, h1]
  simp [sub_eq_add_neg]

theorem compactWeight_integrable (c : ℂ → ℝ) (hc : Continuous c)
    (hs : HasCompactSupport c) (f : ℂ → ℂ) (hf : Continuous f) :
    Integrable (fun z => c z • f z) :=
  (hc.smul hf).integrable_of_hasCompactSupport hs.smul_right

theorem weightedDerivative_integral (c : ℂ → ℝ) (hc : ContDiff ℝ ∞ c)
    (hs : HasCompactSupport c) (f : ℂ → ℂ) (hf : ContDiff ℝ ∞ f) (v : ℂ) :
    (∫ z : ℂ, c z • fderiv ℝ f z v) =
      -(∫ z : ℂ, fderiv ℝ c z v • f z) := by
  apply integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable
  · exact compactWeight_integrable _
      ((hc.continuous_fderiv (by simp)).clm_apply continuous_const)
      (hs.fderiv_apply ℝ v) _ hf.continuous
  · exact compactWeight_integrable _ hc.continuous hs _
      ((hf.continuous_fderiv (by simp)).clm_apply continuous_const)
  · exact compactWeight_integrable c hc.continuous hs f hf.continuous
  · intro z _
    exact (hc.differentiable (by simp)).differentiableAt
  · intro z _
    exact (hf.differentiable (by simp)).differentiableAt

/-- The actual coefficient of `dc ∧ a` in the positively oriented frame `(1,I)`. -/
def cutoffResidual (c : ℂ → ℝ) (a : smoothForms ℂ ℂ 1) (z : ℂ) : ℂ :=
  fderiv ℝ c z 1 • oneFormComponent a Complex.I z -
    fderiv ℝ c z Complex.I • oneFormComponent a 1 z

theorem cutoffResidual_integrable (c : ℂ → ℝ) (hc : ContDiff ℝ ∞ c)
    (hs : HasCompactSupport c) (a : smoothForms ℂ ℂ 1) : Integrable (cutoffResidual c a) :=
  (compactWeight_integrable _ ((hc.continuous_fderiv (by simp)).clm_apply continuous_const)
    (hs.fderiv_apply ℝ 1) _ (oneFormComponent_smooth a Complex.I).continuous).sub
  (compactWeight_integrable _ ((hc.continuous_fderiv (by simp)).clm_apply continuous_const)
    (hs.fderiv_apply ℝ Complex.I) _ (oneFormComponent_smooth a 1).continuous)

/-- Local Stokes with a compact cutoff, proved from genuine Bochner integration
by parts. It has no boundary or integrability assumption on the smooth form. -/
theorem integral_cutoff_extDeriv (c : ℂ → ℝ) (hc : ContDiff ℝ ∞ c)
    (hs : HasCompactSupport c) (a : smoothForms ℂ ℂ 1) :
    (∫ z : ℂ, c z • extDeriv a.val z ![1, Complex.I]) =
      -(∫ z : ℂ, cutoffResidual c a z) := by
  have hf := oneFormComponent_smooth a Complex.I
  have hg := oneFormComponent_smooth a 1
  have h1 := compactWeight_integrable c hc.continuous hs _
    ((hf.continuous_fderiv (by simp)).clm_apply (continuous_const (y := (1 : ℂ))))
  have h2 := compactWeight_integrable c hc.continuous hs _
    ((hg.continuous_fderiv (by simp)).clm_apply (continuous_const (y := Complex.I)))
  have h3 := compactWeight_integrable _
    ((hc.continuous_fderiv (by simp)).clm_apply (continuous_const (y := (1 : ℂ))))
    (hs.fderiv_apply ℝ 1) _ hf.continuous
  have h4 := compactWeight_integrable _
    ((hc.continuous_fderiv (by simp)).clm_apply (continuous_const (y := Complex.I)))
    (hs.fderiv_apply ℝ Complex.I) _ hg.continuous
  simp_rw [extDeriv_oneForm_basis, smul_sub]
  rw [integral_sub h1 h2, weightedDerivative_integral c hc hs _ hf,
    weightedDerivative_integral c hc hs _ hg]
  change _ = -(∫ z : ℂ, fderiv ℝ c z 1 • oneFormComponent a Complex.I z -
    fderiv ℝ c z Complex.I • oneFormComponent a 1 z)
  rw [integral_sub h3 h4]
  abel

end WP.Geometry.ProjectiveStokes
