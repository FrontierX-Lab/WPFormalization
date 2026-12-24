import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicWaistFormUnique

/-! Read analyticity and a simple pole through a noncritical complex coordinate. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Filter Set Metric
open scoped Topology

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Genus

variable {X f P : ℂ → ℂ} {z : ℂ}

theorem spin_analytic_via (ha : AnalyticAt ℂ X z) (hn : deriv X z ≠ 0)
    (hf : AnalyticAt ℂ (f ∘ X) z) : AnalyticAt ℂ f (X z) := by
  let L := HasStrictDerivAt.localInverse X (deriv X z) z ha.hasStrictDerivAt hn
  have hl : AnalyticAt ℂ L (X z) := ha.analyticAt_localInverse hn
  have hi : L (X z) = z := (ha.hasStrictDerivAt.eventually_left_inverse hn).self_of_nhds
  have hi' : ∀ᶠ u in 𝓝 (X z), X (L u) = u := ha.hasStrictDerivAt.eventually_right_inverse hn
  refine (hf.comp_of_eq hl hi).congr ?_
  filter_upwards [hi'] with u hu
  rw [Function.comp_apply,Function.comp_apply,hu]

theorem spin_pole_via (ha : AnalyticAt ℂ X 0) (hn : deriv X 0 ≠ 0)
    (hp : AnalyticAt ℂ P 0) (he : ∀ᶠ z in 𝓝 (0 : ℂ), z ≠ 0 →
      z * f (X z) = P z / deriv X z ^ 2) :
    ∃ F : ℂ → ℂ, AnalyticAt ℂ F (X 0) ∧ F (X 0) = P 0 / deriv X 0 ∧
      ∀ᶠ w in 𝓝 (X 0), w ≠ X 0 → F w = (w - X 0) * f w := by
  let F := Function.update (fun w => (w - X 0) * f w) (X 0) (P 0 / deriv X 0)
  have he₀ : F (X 0) = P 0 / deriv X 0 := Function.update_self _ _ _
  have he' : ∀ w, w ≠ X 0 → F w = (w - X 0) * f w :=
    fun _ h => Function.update_of_ne h _ _
  refine ⟨F,spin_analytic_via ha hn ?_,he₀,Eventually.of_forall he'⟩
  have hs : AnalyticAt ℂ (dslope X 0) 0 := by
    let U := {z | DifferentiableAt ℂ X z}
    have hu : U ∈ 𝓝 (0 : ℂ) := Complex.analyticAt_iff_eventually_differentiableAt.mp ha
    exact ((Complex.differentiableOn_dslope hu).mpr
      (show DifferentiableOn ℂ X U from fun _ hz =>
        DifferentiableAt.differentiableWithinAt hz)).analyticAt hu
  refine (hs.mul (hp.div (ha.deriv.pow 2) (pow_ne_zero _ hn))).congr ?_
  filter_upwards [he,ha.hasStrictDerivAt.eventually_left_inverse hn] with z hz hi
  change dslope X 0 z * (P z / deriv X z ^ 2) = F (X z)
  by_cases h : z = 0
  · rw [h,dslope_same,he₀]
    field_simp
  have hv : X z ≠ X 0 := by
    intro ht
    rw [ht,(ha.hasStrictDerivAt.eventually_left_inverse hn).self_of_nhds] at hi
    exact h hi.symm
  rw [he' _ hv,← hz h,← mul_assoc]
  simp [dslope_of_ne _ h,slope_def_field,h]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Genus
