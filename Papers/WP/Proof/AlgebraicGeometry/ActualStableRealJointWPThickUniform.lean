import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThickDensity
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThickTransfer
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPDeligneBound

/-! One uniform bound for the total absolute reference curvature around any stable fibre. -/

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

open Surface
variable (U : UniformizesCurves hr)


open Extension

def verticalMass (hx : x ∈ smoothOpen hr i) (S : Sys) (k : Fin S.size) (z : ℂ) : ℝ :=
  let _ := hx.2
  S.weight k k z * ‖S.verticalReading R₀ hx.1 D₀ (atlas hr) (atlas hr₁) μ k z‖

theorem weight_positive (S : Sys) (k : Fin S.size) (z : ℂ) :
    0 ≤ S.weight k k z := by
  rw [System.weight,System.total]
  exact mul_nonneg (S.disk k).pad.nonneg (div_nonneg
    ((S.disk k).cutoff_nonneg _) (Finset.sum_nonneg fun j _ => (S.disk j).cutoff_nonneg _))

theorem vertical_integrable (hx : x ∈ smoothOpen hr i) (S : Sys) (k : Fin S.size) :
    Integrable (verticalMass μ hx S k) := by
  let _ := hx.2
  obtain ⟨A,ha⟩ := S.nearby_curvature R₀ hx.1 D₀ (atlas hr) (atlas hr₁) μ
  have hc := (S.weight_smooth k k).continuous.mul (A.continuous (c₀ x) k).norm
  apply (hc.integrable_of_hasCompactSupport (S.weight_compact k).mul_right).congr
  filter_upwards with z
  change S.weight k k z * ‖A.vertical (c₀ x) k z‖ = S.weight k k z *
    ‖S.verticalReading R₀ hx.1 D₀ (atlas hr) (atlas hr₁) μ k z‖
  by_cases hz : S.weight k k z = 0
  · rw [hz,zero_mul,zero_mul]
  have ht := Metric.ball_subset_closedBall (Metric.ball_subset_ball (S.disk k).small_lt.le
    (S.weight_inner k (subset_tsupport _ hz)))
  exact congrArg (fun v : ℝ => S.weight k k z * ‖v‖)
    (ha.reading S R₀ hx.1 D₀ (atlas hr) (atlas hr₁) μ k z ht _ _)

theorem vertical_bound (hf : FlatAtSites hr (forget hr).nodeLocus μ)
    (i : Idx) {p : V} (hp : p ∈ (charts hr).C.chart i) :
    ∃ b : ℝ, ∀ᶠ x in 𝓝 p, ∀ hx : x ∈ smoothOpen hr i,
      ∃ S : Forget.Fibre.System (forget hr) ((domains hr).curve i (c₀ x)),
        (∑ k, ∫ z, verticalMass μ hx S k z) ≤ b := by
  let _ := compact hr
  obtain ⟨W,hW⟩ := adapted_windows (frames hr) hr
  obtain ⟨B,hB,D,hD,_⟩ := hW i (c₀ p) hp
  obtain ⟨E,φ,hφ,hk,h₀,he⟩ :=
    common_norm R₀ hp D₀ (atlas hr) (atlas hr₁) μ hW (forget hr) hf
  obtain ⟨b,hb⟩ := variation_bound R₀ hp D₀ (atlas hr) (atlas hr₁) μ (forget hr) E hD
    (W.contains i (c₀ p) hp) hφ hk h₀
  refine ⟨b,?_⟩
  filter_upwards [(c₀).continuous.continuousAt.eventually (he.and hb)] with x h hx
  obtain ⟨hw,v,hv,_⟩ := h.1 hx.1 hx.2
  exact h.2 hx.1 hx.2 hw v hv
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
