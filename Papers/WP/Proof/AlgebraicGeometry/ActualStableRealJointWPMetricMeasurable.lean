import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPMetricPanels

/-! Measurability and finiteness for genuine singular upper metrics. -/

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
local notation "d₁" => WP.dimension g (n + 1)
local notation "R₁" => comparisons hr₁
local notation "J₁" => Index (families hr₁)

variable {hr} (μ : SourceMetric hr) (N : InteriorSource hr)
    {W : NormalWindows (frames hr)} (hW : AdaptedWindows W)
    {i : Index (families hr)} {x : RealModel (WP.dimension g n)}

local notation "Y" => Pieces.curve (domains hr) i (c₀ x)
local notation "Sys" => Forget.Fibre.System (forget hr) (Y)

open Moving.FibreIntegral Moving.FibreIntegral.Relative.Density

open Forget.Fibre Physical.Liouville

theorem interior_measurable (hx : x ∈ smoothOpen hr i) (S : Sys) (k : Fin S.size) :
    Measurable (interiorDensity μ N hx S k) := by
  classical
  let u := interiorDensity μ N hx S k
  let f (j : ℕ) := ({0} : Set ℂ).piecewise (fun _ => u 0) (variation μ (approximation N j) hx S k)
  have hf (j : ℕ) : Measurable (f j) := Measurable.piecewise
    (measurableSet_singleton _) measurable_const
    (variation_continuous μ (approximation N j) hx S k).measurable
  apply measurable_of_tendsto_metrizable hf
  refine tendsto_pi_nhds.mpr fun z => tendsto_const_nhds.congr' ?_
  by_cases hz : z = 0
  · subst z
    filter_upwards with j
    simp [f, u]
  filter_upwards [variation_stable μ N hx S k hz] with j hj
  simp only [f, piecewise, mem_singleton_iff, ite_eq_right hz, hj]

theorem finite_of_panels {κ : Type} [Fintype κ] {b : κ → ℂ → ℝ} (hb : ∀ j, Integrable (b j))
    (hx : x ∈ smoothOpen hr i) (S : Sys) (P : Panels (interiorDensity μ N hx S) b) :
    finiteReading μ N hx ∧
      ‖interiorValue μ N hW i x‖ ≤ ‖deligneValue μ hW i x‖ + 2 * π ^ 2 * ∑ j, ∫ z, b j z := by
  obtain ⟨hi,he⟩ := P.estimate (interior_measurable μ N hx S) hb
  refine ⟨⟨S, hi⟩, ?_⟩
  rw [interior_formula μ N hW hx S hi]
  refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [norm_mul, Real.norm_of_nonneg (show 0 ≤ 2 * π ^ 2 by positivity)]
  exact mul_le_mul_of_nonneg_left he (by positivity)

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
