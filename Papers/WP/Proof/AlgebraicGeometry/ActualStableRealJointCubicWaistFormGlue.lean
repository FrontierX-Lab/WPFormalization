import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicWaistFormAnalysis

/-! Regularize the coefficient at the two distinct marked points. -/

noncomputable section
set_option autoImplicit false
open Filter Set Metric
open scoped Topology

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Genus

theorem spin_pair_extend {U B : ℂ} {f a b : ℂ → ℂ} {R : ℝ} (h : U ≠ B)
    (hf : ∀ w ∈ ball (0 : ℂ) R, w ≠ U → w ≠ B → AnalyticAt ℂ f w)
    (ha : AnalyticAt ℂ a U) (ha' : ∀ᶠ w in 𝓝 U, w ≠ U → a w = (w - U) * f w)
    (hb : AnalyticAt ℂ b B) (hb' : ∀ᶠ w in 𝓝 B, w ≠ B → b w = (w - B) * f w) :
    ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F (ball (0 : ℂ) R) ∧
      (∀ w ∈ ball (0 : ℂ) R, w ≠ U → w ≠ B → F w = (w - B) * (w - U) * f w) ∧
      F B = (B - U) * b B := by
  let F := fun w => if w = B then (B - U) * b B else if w = U then (U - B) * a U
    else (w - B) * (w - U) * f w
  have he (w : ℂ) (hu : w ≠ U) (hv : w ≠ B) : F w = (w - B) * (w - U) * f w := by
    simp [F,hu,hv]
  refine ⟨F,?_,fun w _ => he w,by simp [F]⟩
  intro w hw
  by_cases hu : w = U
  · subst w
    have hh : AnalyticAt ℂ (fun w => (w - B) * a w) U :=
      (analyticAt_id.sub analyticAt_const).mul ha
    refine hh.congr ?_
    filter_upwards [ha',eventually_ne_nhds h] with z hz hz'
    by_cases hz₀ : z = U
    · simp [F,hz₀,h]
    rw [hz hz₀,he z hz₀ hz',mul_assoc]
  by_cases hv : w = B
  · subst w
    have hh : AnalyticAt ℂ (fun w => (w - U) * b w) B :=
      (analyticAt_id.sub analyticAt_const).mul hb
    refine hh.congr ?_
    filter_upwards [hb',eventually_ne_nhds h.symm] with z hz hz'
    by_cases hz₀ : z = B
    · simp [F,hz₀]
    rw [hz hz₀,he z hz' hz₀]
    ring
  have hh : AnalyticAt ℂ (fun w => (w - B) * (w - U) * f w) w :=
    ((analyticAt_id.sub analyticAt_const).mul
      (analyticAt_id.sub analyticAt_const)).mul (hf w hw hu hv)
  refine hh.congr ?_
  filter_upwards [eventually_ne_nhds hu,eventually_ne_nhds hv] with z hu' hv'
  exact (he z hu' hv').symm

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Genus
