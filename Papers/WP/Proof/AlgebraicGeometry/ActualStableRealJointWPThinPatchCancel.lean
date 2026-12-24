import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinLogFactor

/-! Actual algebraic patch formula after cancelling the simple-pole frame at a cusp. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set

variable {g n : ℕ} (hr : 2 < 2 * g + n)

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint
open Forget Forget.Descent Pieces Pieces.Moving
open Collision (stable_succ dimension_succ)
open Collision.FibrePatch Forget.Fibre.System
open Physical Physical.SmoothCurves Physical.Holonomy.Goldman.Periods
namespace Drop

open scoped Real
open Forget.Fibre Physical.Liouville Surface WP.Geometry.Prestable
local notation "k₀" => Spec (CommRingCat.of ℂ)
open Metric WP.Geometry.ComponentStability
open scoped Manifold

namespace Thin

variable {hr} (μ : SourceMetric hr) (U : UniformizesCurves hr)
    (R : StableMarkedCurveFamily k₀ g n) [Smooth R.prestable.projection]
    (S : Forget.Fibre.System (forget hr) R) (k : Fin S.size)
local notation "Dₖ" => System.disk S k
local notation "Wₖ" => System.weight S k k
open Moving.FibreIntegral

open Relative

variable (D : Patch (forget hr) R)
local notation "A₀" => Deligne.Adjunction.atlas R
local notation "W'" q:max => ActualRelativeCanonicalModuleFrame.originalOpen ((A₀) q)
local notation "d₀" => dimension_succ hr
local notation "h₁" => stable_succ hr
attribute [local instance] finiteType

theorem patch_cancel {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (hn : deriv f 0 ≠ 0) (hz : f 0 = 0 ↔ ∃ t, D.disk.point 0 = R.prestable.marks t) :
    ∃ H : ℂ → ℝ, LogFrame H 0 ∧ ∀ᶠ z in 𝓝 (0 : ℂ),
      (∀ j, D.disk.point z ≠ R.prestable.marks j) →
      Real.log (hyperbolicSquare hr U D.i (D.a z)) + hyperbolicLog hr U D.disk z +
        Real.log (Complex.normSq (f z)) = H z := by
  classical
  let q := D.disk.point 0 (IsLocalRing.closedPoint ℂ)
  have hq : ⊤ ≤ D.disk.point 0 ⁻¹ᵁ (W' q) := by
    intro y _
    rw [Subsingleton.elim y (IsLocalRing.closedPoint ℂ)]
    exact ((A₀) q).originalOpen_mem
  have h₀ : (0 : ℂ) ∈ ball 0 D.disk.r := mem_ball_self D.disk.pos
  have hc := ball_subset_closedBall h₀
  let _ : IsAffine (W' q) := ((A₀) q).originalOpen_isAffine
  obtain ⟨t, ht⟩ := D.disk.read_tangent hc hq
  have ha := (D.disk.analytic_readOn t hc hq).deriv
  let a := D.disk.readOn (jetFunction (C := R) q t)
  have hb := D.disk.analytic_readOn (jetFunction (C := R) q t) hc hq
  have hb' : a 0 ≠ 0 := by
    by_cases h : ∃ j, D.disk.point 0 = R.prestable.marks j
    · obtain ⟨j,hj⟩ := h
      exact jet_at_mark D.disk q j hj hq t ht
    exact left_ne_zero_of_mul
      (patch_formula D U q h₀ (not_exists.mp h) hq t ht).1
  let d : ℕ := if ∃ j, D.disk.point 0 = R.prestable.marks j then 1 else 0
  obtain ⟨u, hu, hu', he⟩ := D.scalar_order q d₀ (atlas hr) (atlas h₁) hq
  obtain ⟨v, hv, hv', he'⟩ := log_factor hf hn d
    (by unfold d; split <;> simp) (by rw [hz]; unfold d; split <;> rename_i hh <;> simp [hh])
  have h₁' : LogFrame (fun w => Real.log
      (Complex.normSq (deriv (D.disk.readOn t) w / (a w * u w)))) 0 :=
    LogFrame.of_unit (ha.div (hb.mul hu) (mul_ne_zero hb' hu'))
      (div_ne_zero ht (mul_ne_zero hb' hu')) (Eventually.of_forall fun _ => rfl)
  have h₂ : LogFrame (fun w => Real.log (Complex.normSq (v w))) 0 :=
    LogFrame.of_unit hv hv' (Eventually.of_forall fun _ => rfl)
  refine ⟨_,(log_difference h₁' (LogFrame.constant (Real.log 2))).add h₂,?_⟩
  filter_upwards [ball_mem_nhds (0 : ℂ) D.disk.pos, D.disk.on_open hc hq,
    ha.continuousAt.eventually_ne ht, he, hv.continuousAt.eventually_ne hv'] with
      z hw hw₁ hw₂ hw₃ hw₄ ho
  have hm := (patch_formula D U q hw ho hw₁ t hw₂).1
  have hh := (patch_formula D U q hw ho hw₁ t hw₂).2
  have hs : D.scalar q z = u z * z ^ d := hw₃
  rw [hs, ← mul_assoc] at hm hh
  rw [Function.comp_apply] at hh
  rw [hh,he',Pi.add_apply,Pi.sub_apply]
  have h := log_remove _ _ (v z) 1 _ (hyperbolicLog hr U D.disk z) 0 hw₂
    (left_ne_zero_of_mul hm) hw₄ (right_ne_zero_of_mul hm)
  simpa only [sub_zero,Complex.normSq_one,Real.log_one] using h

end Thin
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
