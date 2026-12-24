import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPMetricPanelCuff

/-! The half-plane estimate furnishes a single majorant for every collar. -/

noncomputable section
set_option autoImplicit false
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

attribute [local instance] finiteType
local notation "hr₁" => stable_succ hr
local notation "V" => RealModel (WP.dimension g n)
local notation "Idx" => Index (families hr)
local notation "d₀" => WP.dimension g n
local notation "c₀" => complexify d₀
local notation "R₀" => comparisons hr
local notation "D₀" => dimension_succ hr

open scoped Real


open Physical.Boundary

variable {β : Type} (K : Set ℂ) (B : ℝ) (α : Type) (a : β → ℝ)

def panelCap : α ⊕ β → ℂ → ℝ
  | .inl _ => K.indicator (fun _ => B)
  | .inr j => fun z => ‖a j‖ * collarRegion.indicator (fun p => collarMajorant B p.1)
      (Complex.measurableEquivRealProd z)

theorem cap_integrable (hk : IsCompact K) (j : α ⊕ β) : Integrable (panelCap K B α a j) := by
  cases j with
  | inl i =>
    exact (integrable_indicator_iff hk.measurableSet).mpr
      (integrableOn_const hk.measure_lt_top.ne)
  | inr i =>
    have hm : MeasurableSet collarRegion := measurableSet_Ioi.prod measurableSet_Icc
    have hi := (integrable_indicator_iff hm).mpr (collar_majorant B)
    exact (Complex.volume_preserving_equiv_real_prod.integrable_comp_of_integrable
      hi).const_mul ‖a i‖

theorem cap_of_metric (hB : 0 ≤ B) (f : α → ℂ → ℝ) (C : β → CollarPatch B)
    (hf : ∀ j, ∀ᵐ z, ‖f j z‖ ≤ K.indicator (fun _ => B) z)
    (j : α ⊕ β) : ∀ᵐ z, ‖pieceDensity f a C j z‖ ≤ panelCap K B α a j z := by
  cases j with
  | inl i => exact hf i
  | inr i =>
    filter_upwards with z
    let p := Complex.measurableEquivRealProd z
    simp only [pieceDensity, panelCap, norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    by_cases h : p ∈ (C i).part
    · have hz := (C i).inside h
      rw [indicator_of_mem h, indicator_of_mem hz]
      have ht : 1 < p.1 := hz.1
      have hu : Metric.ball (logPosition p) p.1 ⊆ (C i).strip := fun w hw =>
        (C i).covers p h w (strip_disk p hw).1 (strip_disk p hw).2
      exact collar_entropy (zero_lt_one.trans ht) ((C i).holomorphic.mono hu)
        (fun w hw => (C i).upper w (hu hw)) ((C i).metric p h) ((C i).scale p h)
    rw [indicator_of_notMem h, norm_zero]
    apply indicator_nonneg
    intro q hq
    have h₁ : 1 < q.1 := hq.1
    have : 0 < q.1 := zero_lt_one.trans h₁
    unfold collarMajorant collarPower
    positivity

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
