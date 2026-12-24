import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPGenusActive

/-! A uniform bound for the fibre term of the actual hyperbolic potential. -/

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


local notation "Q" => source hr


open WP.Geometry.Prestable WP.Geometry.SectionConormal Extension Metric
local notation "k₀" => Spec (CommRingCat.of ℂ)
variable {h : 2 < 2 * g + n} (V₀ : UniformizesCurves h) (M : SourceMetric h)
local notation "Q₀" => source h
variable (hf : FlatAtSites h (specialSites h) M)

local notation "Iₙ" => Index (families h)
local notation "Rₙ" => RealModel (WP.dimension g n)
local notation "cₙ" => complexify (WP.dimension g n)
local notation "Uₙ" => Surface.uniformizes h
open Thin

include hf in
theorem marked_raw_bounded (i : Iₙ) (p : Rₙ) (hp : p ∈ (charts h).C.chart i) :
    ∃ b : ℝ, ∀ᶠ x in 𝓝 p, ∀ hx : x ∈ smoothOpen h i,
      ∃ S : Forget.Fibre.System (forget h) ((domains h).curve i (cₙ x)),
        ‖∑ k, ∫ z, rawDensity M Uₙ hx S k z‖ ≤ b := by
  obtain ⟨b,hb,h₁⟩ := marked_active_ratio Uₙ M hf
  obtain ⟨u,_,h₂⟩ := Thin.entropy_uniform M Uₙ hf
  obtain ⟨v,h₃'⟩ := vertical_bound M (flat_nodes h hf) i hp
  refine ⟨b * v + u / π,?_⟩
  filter_upwards [h₃'] with x hx' hx
  let _ := hx.2
  let T := (domains h).curve i (cₙ x)
  obtain ⟨S,hS⟩ := hx' hx
  obtain ⟨he,he'⟩ := h₂ T S
  refine ⟨S,le_trans (absolute_sum _ _ _ b (raw_integrable M Uₙ hx S)
    (vertical_integrable M hx S) he ?_) (add_le_add (mul_le_mul_of_nonneg_left hS hb)
      (div_le_div_of_nonneg_right he' Real.pi_pos.le))⟩
  intro k
  have h₀ : ∀ᵐ z : ℂ, z ≠ 0 := by
    rw [ae_iff]
    simpa only [not_not, Set.ofPred_eq_eq_singleton] using
      (measure_singleton (μ := volume) (0 : ℂ))
  filter_upwards [h₀] with z hz
  by_cases hw : S.weight k k z = 0
  · simp only [rawDensity,verticalMass,entropy,hw,zero_mul,mul_zero,zero_div,
      norm_zero,add_zero,le_refl]
  obtain ⟨ht,ho⟩ := Thin.cell_point T S k (subset_tsupport _ hw) hz
  unfold rawDensity verticalMass entropy
  apply raw_le (weight_positive S k z) (Real.exp_pos _).le
  intro hn
  exact h₁ (S.patch k) ht ho (vertical_support M hx S k ht hn)

variable (μₙ : SourceMetric h) {Wₙ : NormalWindows (frames h)} (hWₙ : AdaptedWindows Wₙ)
local notation "vₙ" => interiorValue μₙ (markedMetric h) hWₙ

variable (hd : 0 < WP.dimension g n)
include hd

theorem marked_bounded_near (hμ : FlatAtSites h (specialSites h) μₙ)
    (i : Iₙ) (p : Rₙ) (hp : p ∈ (charts h).C.chart i) :
    ∃ b : ℝ, ∀ᶠ x in 𝓝 p, x ∈ smoothOpen h i → ‖vₙ i x‖ ≤ b := by
  obtain ⟨b,hb⟩ := deligneValue_bound μₙ hWₙ hd (flat_nodes h hμ) i hp
  obtain ⟨c,hc⟩ := marked_raw_bounded μₙ hμ i p hp
  refine ⟨b + ‖2 * π ^ 2‖ * c,?_⟩
  filter_upwards [hb,hc] with x hx' hx'' hx
  obtain ⟨S,hS⟩ := hx'' hx
  rw [marked_value h μₙ hWₙ,raw_formula μₙ Uₙ hWₙ hx S (raw_integrable μₙ Uₙ hx S)]
  refine (norm_add_le _ _).trans (add_le_add (hx' hx) ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left hS (norm_nonneg _)

theorem marked_bounded (hμ : FlatAtSites h (specialSites h) μₙ)
    (i : Iₙ) (p : Rₙ) (hp : p ∈ (charts h).C.chart i) (_hn : p ∉ smoothOpen h i) :
    ∃ b : ℝ, ∀ᶠ x in 𝓝 p, x ∈ smoothOpen h i → ‖vₙ i x‖ ≤ b :=
  marked_bounded_near μₙ hWₙ hd hμ i p hp

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
