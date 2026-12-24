import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneGermBound

/-! Uniform control of the unclipped field on every chart without a labeled root. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter MeasureTheory Metric InnerProductSpace
open scoped Topology ContDiff Real

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving

open WP.AlgebraicGeometry.MarkedCurves.Deligne
open WP.AlgebraicGeometry.MarkedCurves.Deligne.Symbol

local notation "ground" => Spec (CommRingCat.of ℂ)

namespace FibreIntegral.Plane

open Forget.Fibre.Division
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : E × ℂ → ℝ} {c d : E × ℂ → ℂ} {x y : E} {z : ℂ}
    {w f : ℂ → ℝ} {φ : ℝ → ℝ} {P S R B : ℝ} {q : E → ℂ}

theorem Retains.mono {A : ℝ} (hφ : Retains φ B) (h : A ≤ B) : Retains φ A :=
  fun u hu => hφ u (hu.trans h)

theorem vertical_unit (hc : AnalyticAt ℂ c (y, z) ∧ c (y, z) ≠ 0) :
    AnalyticAt ℂ (fun l => c (y, l)) z ∧ c (y, z) ≠ 0 :=
  ⟨hc.1.comp (analyticAt_const.prod analyticAt_id),hc.2⟩

theorem unit_near (hm : Continuous m) (hc : UnitNear c x R) (hd : UnitNear d x R) :
    ∃ B : ℝ, ∀ᶠ y in 𝓝 x, ∀ (w f : ℂ → ℝ) (φ : ℝ → ℝ), Retains φ B →
      tsupport w ⊆ ball (0 : ℂ) R → Clipped w f φ (raw m c d) y →
      ∀ z ∈ tsupport w, ReadsUnit (Relative.restrict y m) f z := by
  have hu (z) (hz : z ∈ closedBall (0 : ℂ) R) : ContinuousAt (raw m c d) (x, z) := by
    obtain ⟨h₁,h₂⟩ := hc.self_of_nhds z hz
    obtain ⟨h₃,h₄⟩ := hd.self_of_nhds z hz
    exact raw_regular hm.continuousAt h₁.continuousAt h₃.continuousAt h₂ h₄
  obtain ⟨B,hB⟩ := germ_bound (isCompact_closedBall _ _) _ hu
  refine ⟨B,?_⟩
  filter_upwards [hB,hc,hd] with y hy hc' hd' w f φ hφ hw hf z hz
  have hh := ball_subset_closedBall (hw hz)
  obtain ⟨h₁,h₂⟩ := vertical_unit (hc' z hh)
  obtain ⟨h₃,h₄⟩ := vertical_unit (hd' z hh)
  refine ⟨_,h₁.div h₃ h₄,div_ne_zero h₂ h₄,?_⟩
  filter_upwards [hf.read hφ hz (hy z hh),h₁.continuousAt.eventually_ne h₂,
    h₃.continuousAt.eventually_ne h₄] with l hl hn ht
  simpa [raw,hn,ht,Relative.restrict] using hl

end FibreIntegral.Plane

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving
