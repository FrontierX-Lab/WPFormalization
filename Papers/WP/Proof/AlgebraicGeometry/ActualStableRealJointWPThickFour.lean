import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThickRawBound

/-! Uniform boundedness at the boundary of the four-point potential. -/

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


open WP.Geometry.Prestable WP.Geometry.SectionConormal Tail
local notation "k₀" => Spec (CommRingCat.of ℂ)
local notation "h₃" => (of_decide_eq_true rfl : 2 < 2 * 0 + 3)
variable {h : 2 < 2 * 0 + n} (V₀ : UniformizesCurves h)
    (C : StableMarkedCurveFamily k₀ 0 3) [Smooth C.prestable.projection]
    (s : unit k₀ ≅ markedCotangent C 0) (M : SourceMetric h)

local notation "Q₀" => source h
local notation "I₀" => Index (families (stable_succ h))
local notation "d₊" => WP.dimension 0 (n + 1)

open Sphere Metric WP.Geometry.ComponentStability
open scoped Manifold

variable (R : StableMarkedCurveFamily k₀ 0 n) [Smooth R.prestable.projection]


open Filling WP.V5.Local.BorderedWP WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Local.ConformalWitness.FilledComplex
local notation "U₃" => genusZero_uniformizes h₃
local notation "Δ₀" => linearGroup (markedImage (Classical.choose ((U₃) C)))
local notation "J₃" => develop h₃ (U₃) C
local notation "L₀" => loc h₃ C false

open Clutch.Contract Extension

local notation "h₄" => (of_decide_eq_true rfl : 2 < 2 * 0 + 4)
local notation "P₄" => domains h₄
local notation "F₄" => forget h₄
local notation "Q₄" => source h₄
local notation "I₅" => Index (families (stable_succ h₄))
local notation "d₅" => WP.dimension 0 (4 + 1)
variable (V₄ : UniformizesCurves h₄) (M₄ : SourceMetric h₄)
    (hf : FlatAtSites h₄ (specialSites h₄) M₄) (j : I₅)

local notation "I₄" => Index (families h₄)
local notation "R₄" => RealModel (WP.dimension 0 4)
local notation "c₄" => complexify (WP.dimension 0 4)
local notation "U₄" => Surface.genusZero_uniformizes h₄
open Cylinder

variable (μ₄ : SourceMetric h₄) {W₄ : NormalWindows (frames h₄)} (hW₄ : AdaptedWindows W₄)

local notation "v₄" => interiorValue μ₄ fourMetric hW₄

theorem four_bounded_near (hμ : FlatAtSites h₄ (specialSites h₄) μ₄)
    (i : I₄) (p : R₄) (hp : p ∈ (charts h₄).C.chart i) :
    ∃ b : ℝ, ∀ᶠ x in 𝓝 p, x ∈ smoothOpen h₄ i → ‖v₄ i x‖ ≤ b := by
  obtain ⟨b,hb⟩ := deligneValue_bound μ₄ hW₄ (by decide) (flat_nodes h₄ hμ) i hp
  obtain ⟨c,hc⟩ := four_raw_bounded μ₄ hμ i p hp
  refine ⟨b + ‖2 * π ^ 2‖ * c,?_⟩
  filter_upwards [hb,hc] with x hx' hx'' hx
  obtain ⟨S,hS⟩ := hx'' hx
  rw [four_raw μ₄ hW₄ i x hx S]
  refine (norm_add_le _ _).trans (add_le_add (hx' hx) ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left hS (norm_nonneg _)

theorem four_bounded (hμ : FlatAtSites h₄ (specialSites h₄) μ₄)
    (i : I₄) (p : R₄) (hp : p ∈ (charts h₄).C.chart i) (_hn : p ∉ smoothOpen h₄ i) :
    ∃ b : ℝ, ∀ᶠ x in 𝓝 p, x ∈ smoothOpen h₄ i → ‖v₄ i x‖ ≤ b :=
  four_bounded_near μ₄ hW₄ hμ i p hp

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
