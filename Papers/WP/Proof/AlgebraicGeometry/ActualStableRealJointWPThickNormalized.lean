import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThickLocal

/-! The local trinion estimate in the reference metric. -/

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

include s in
theorem chart_trinion (j : I₀) {z : Model d₊} (hz : z ∈ (Q₀ j).coordinates.domain) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ y in 𝓝 z, ∀ (_ : Smooth ((Q₀).curve j y).prestable.projection),
      testBound C V₀ ((Q₀).curve j y)
        (Real.exp (Real.log (hyperbolicSquare h V₀ j y) - Real.log (M.normSq j y))) K := by
  obtain ⟨b,hb,ht⟩ := local_trinion C s (B := Q₀) (j := j) hz V₀
  have hm := (M.smooth j).continuousOn.continuousAt ((Q₀ j).coordinates.isOpen.mem_nhds hz)
  have hp := M.positive j _ hz
  let δ := M.normSq j z / 2
  have hδ : 0 < δ := half_pos hp
  have he : ∀ᶠ t in 𝓝 z, δ < M.normSq j t :=
    hm.tendsto.eventually (lt_mem_nhds (half_lt_self hp))
  refine ⟨b / δ,div_nonneg hb hδ.le,?_⟩
  filter_upwards [he,ht] with y hy hy' hsm
  obtain ⟨w,v,hw,hv,h₀,ha⟩ := hy' hsm
  refine ⟨w,v,hw,hv,h₀,?_⟩
  intro L t ht' ht₀ hu
  have hs : Smooth ((domains (stable_succ h)).curve j y).prestable.projection := hsm
  rw [square_read,Real.exp_sub,Real.exp_log (cotangentWeight_pos h V₀ _),
    Real.exp_log (hδ.trans hy), div_mul_eq_mul_div, div_mul_eq_mul_div]
  exact div_le_div₀ (mul_nonneg hb (Complex.normSq_nonneg _))
    (ha L t ht' ht₀ hu) hδ hy.le

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
