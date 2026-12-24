import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBrodySheetWeight

/-! Read the hyperbolic metric using a local lift of the original frame. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric Set IsManifold
open scoped Manifold ContDiff Topology UpperHalfPlane MatrixGroups
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
namespace Surface.Variation

open ComplexEtale ComplexEtale.Forget ComplexEtale.Forget.Fibre
open Physical.Holonomy.Goldman.Periods Physical.Holonomy.Goldman.Periods.Filling
open Physical.Holonomy.Goldman.Periods.Filling.Developing
open WP.Analysis.PlanarRegularity WP.Analysis.PlanarRegularity.Beltrami
open WP.V5.GenuineChildCut WP.V5.Local.BorderedWP WP.V5.Local.WPSource
open WP.V5.Local WP.V5.Local.Representation
open WP.V5.Local.ConformalWitness.FilledComplex WP.V5.Local.ConformalWitness.CuspDiskFamily
open Collision (stable_succ dimension_succ)

local notation "K₀" => Spec (CommRingCat.of ℂ)
variable {g n : ℕ} (hr : 2 < 2 * g + n)
local notation "h₊" => stable_succ hr
local notation "𝔻₀" => ball (0 : ℂ) 1
local notation "P₁" => actualWPPeripheral g n hr
local notation "SL₂" => SL(2, ℝ)


open WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison
open Deligne Deligne.Sections
open WP.Geometry.IntrinsicConormalMatching.Coherence
open Deligne.Retained Deligne.Retained.Valuation
open MarkDisk Brody

variable {B : Scheme.{0}} (F : StableMarkedCurveFamily B g (n + 1))
    (r : unit B ≅ markedCotangent F 0)
local notation "σ" => F.prestable.marks 0
local notation "ε" => actualMarkedOpenEvaluation
local notation "π₀" => F.prestable.projection

variable (C : StableMarkedCurveFamily K₀ g (n + 1)) [Smooth C.prestable.projection]

local notation "half" => Brody.expand 0 (1 / 2)

theorem sheet_arc (A : AtMark C) :
    ∃ t : ℂ → ℂ, AnalyticAt ℂ t 0 ∧ t 0 = 0 ∧ deriv t 0 ≠ 0 ∧
      ∀ᶠ z in 𝓝 0, A.D.point (t z) = (sheet hr C ((half) z)).point := by
  have h₀ : sheet hr C 0 ∈ (diskChart h₊ C A.D).source := by
    rw [sheet_zero]
    exact ⟨0,mem_ball_self A.D.pos,A.center⟩
  let t := coordinate h₊ (C := C) A.D ∘ sheet hr C
  have hz := mem_ball_self (x := (0 : ℂ)) (by norm_num : (0 : ℝ) < 1)
  obtain ⟨ha,hd⟩ := sheet_regular hr C A.D hz h₀
  have ht : ∀ᶠ z in 𝓝 0, A.D.point (t z) = (sheet hr C z).point := by
    filter_upwards [(sheet_smooth hr C hz).continuousAt.eventually
      ((diskChart h₊ C A.D).open_source.eventually_mem h₀)] with z hw
    exact (coordinate_spec h₊ A.D (x := sheet hr C z) hw).2
  have ht₀ : t 0 = 0 := by
    apply A.D.inj (ball_subset_closedBall ((coordinate_spec h₊ A.D
      (x := sheet hr C 0) h₀).1)) (mem_closedBall_self A.D.pos.le)
    change A.D.point (t 0) = A.D.point 0
    rw [ht.self_of_nhds,sheet_zero,A.center]
    rfl
  have hh : (half) 0 = 0 := by simp [Brody.expand]
  have h₁ : AnalyticAt ℂ (half) 0 := by unfold Brody.expand; fun_prop
  refine ⟨t ∘ (half),ha.comp_of_eq h₁ hh,by rw [Function.comp_apply,hh,ht₀],?_,?_⟩
  · have h₂ : AnalyticAt ℂ t ((half) 0) := hh.symm ▸ ha
    rw [deriv_comp 0 h₂.differentiableAt half_deriv.differentiableAt,hh,half_deriv.deriv]
    exact mul_ne_zero hd (by norm_num)
  · have hc := h₁.continuousAt.tendsto
    rw [hh] at hc
    exact hc.eventually ht

end Surface.Variation
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
