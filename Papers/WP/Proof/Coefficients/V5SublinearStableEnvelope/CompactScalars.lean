import Papers.WP.Proof.Coefficients.V5StableEnvelope.LiteralScale
import Papers.WP.Proof.Analysis.ParameterInverse
import Papers.WP.Proof.Volumes.PrefactorIntegration

noncomputable section
set_option autoImplicit false
namespace WP.V5.Stage1.SublinearEnvelope
open Set WP.Analysis WP.V5.Stage1.StableEnvelope
open scoped Topology

lemma compact_positive_bounds (f : ℝ → ℝ) (y : ℝ)
    (hf : ContinuousOn f (Icc 0 y)) (hp : ∀ x ∈ Icc 0 y, 0 < f x) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x ∈ Icc 0 y, C⁻¹ ≤ f x ∧ f x ≤ C := by
  obtain ⟨a,ha⟩ := isCompact_Icc.bddAbove_image hf
  obtain ⟨b,hb⟩ := isCompact_Icc.bddAbove_image
    (hf.inv₀ (fun x hx => (hp x hx).ne'))
  let C := max 1 (max a b)
  have hC : 1 ≤ C := le_max_left _ _
  have hCp : 0 < C := by linarith
  refine ⟨C,hC,?_⟩
  intro x hx
  have hfC : f x ≤ C := (ha ⟨x,hx,rfl⟩).trans ((le_max_left a b).trans (le_max_right _ _))
  have hiC : (f x)⁻¹ ≤ C := (hb ⟨x,hx,rfl⟩).trans ((le_max_right a b).trans (le_max_right _ _))
  exact ⟨(inv_le_comm₀ hCp (hp x hx)).mpr hiC,hfC⟩

lemma positive_bounds_mono {c C z : ℝ} (hc : 1 ≤ c) (hcC : c ≤ C)
    (hz : c⁻¹ ≤ z ∧ z ≤ c) : C⁻¹ ≤ z ∧ z ≤ C := by
  have hc0 : 0 < c := by linarith
  have hC0 : 0 < C := lt_of_lt_of_le hc0 hcC
  exact ⟨((inv_le_inv₀ hC0 hc0).mpr hcC).trans hz.1,hz.2.trans hcC⟩

/-- All source scalar functions are controlled on the actual compact
subcritical interval, including x=0. No assertion at x=xc is made. -/
theorem compact_scalar_bounds (y : ℝ) (hy : y ∈ Ico 0 xCritical) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x ∈ Icc 0 y,
      (C⁻¹ ≤ a (inverseY x) ∧ a (inverseY x) ≤ C) ∧
      (C⁻¹ ≤ sourceRho x ∧ sourceRho x ≤ C) ∧
      (C⁻¹ ≤ A (inverseY x) ∧ A (inverseY x) ≤ C) ∧
      (C⁻¹ ≤ sourceAction x ∧ sourceAction x ≤ C) := by
  have hx (x : ℝ) (h : x ∈ Icc 0 y) : x ∈ Ico 0 xCritical := ⟨h.1,h.2.trans_lt hy.2⟩
  have hY (x : ℝ) (h : x ∈ Icc 0 y) : inverseY x ∈ Ico 0 y₀ :=
    (inverseY_branch x (hx x h)).1
  have hinv : ContinuousOn inverseY (Icc 0 y) := fun x h =>
    (inverseY_analyticAt_interior x (hx x h)).continuousAt.continuousWithinAt
  have ha : ContinuousOn (fun x => a (inverseY x)) (Icc 0 y) :=
    a_continuous.comp_continuousOn hinv
  have hr : ContinuousOn sourceRho (Icc 0 y) :=
    (continuousOn_iff_continuous_domRestrict.mpr r_continuous_interior).comp hinv hY
  have hA : ContinuousOn (fun x => A (inverseY x)) (Icc 0 y) :=
    (A_continuousOn_closed_parameter.mono Ico_subset_Icc_self).comp hinv hY
  have hS : ContinuousOn sourceAction (Icc 0 y) := by
    have he : sourceAction = Z ∘ inverseY := funext sourceAction_eq_Z
    rw [he]
    exact Z_continuousOn_parameter.comp hinv hY
  obtain ⟨ca,hca,ha⟩ := compact_positive_bounds _ y ha (fun x h => a_pos _ (hY x h))
  obtain ⟨cr,hcr,hr⟩ := compact_positive_bounds _ y hr (fun x h => r_pos _ (hY x h))
  obtain ⟨cA,hcA,hA⟩ := compact_positive_bounds _ y hA
    (fun x h => marked_A_pos _ ⟨(hY x h).1,(hY x h).2.le⟩)
  obtain ⟨cS,hcS,hS⟩ := compact_positive_bounds _ y hS
    (fun x h => by rw [sourceAction_eq_Z];exact marked_Z_pos _ (hY x h))
  let C := max (max ca cr) (max cA cS)
  have hcaC : ca ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hcrC : cr ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have hcAC : cA ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hcSC : cS ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C,hca.trans hcaC,?_⟩
  intro x h
  exact ⟨positive_bounds_mono hca hcaC (ha x h),positive_bounds_mono hcr hcrC (hr x h),
    positive_bounds_mono hcA hcAC (hA x h),positive_bounds_mono hcS hcSC (hS x h)⟩

end WP.V5.Stage1.SublinearEnvelope
