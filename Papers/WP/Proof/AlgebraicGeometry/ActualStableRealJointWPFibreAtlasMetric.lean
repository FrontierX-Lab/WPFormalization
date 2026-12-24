import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFibreAtlasNorm

/-! The genuine genus-zero weights are positive and compatible without any family hypothesis. -/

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

open Surface
variable (U : Surface.UniformizesCurves hr)
local notation "Q₁" => domains hr₁
local notation "Y₁" i:max z:max => Pieces.curve (Q₁) i z

theorem square_compatible (a : Arrow R₁) (z : Model d₁) (hz : z ∈ (diagram R₁).overlap a)
    (hs : z ∈ valid hr₁ a.i) :
    hyperbolicSquare hr U a.i z =
      Complex.normSq ((cotangent hr₁ 0).changeFrame a z) *
        hyperbolicSquare hr U a.j (a.branch.change z) := by
  have hx := a.branch.source hz
  have hy := a.branch.target (a.branch.change.map_source hz)
  obtain ⟨e, he⟩ := exists_iso_of_point hx hy (a.branch.left z hz) (a.branch.right z hz)
  have hf : (cotangent hr₁ 0).changeFrame a z = factor R₁ a.i a.j 0 (a.branch.point z) :=
    (Pieces.marked R₁).changeFrame_eq 0 (Pieces.frames R₁ 0) a hz
  rw [hf, factor_point hx hy e he 0]
  exact square_iso hr U e hs

def hyperbolicMetric
    (hs : ∀ i, ContDiffOn ℝ ∞ (hyperbolicSquare hr U i) (valid hr₁ i)) :
    InteriorSource hr := by
  exact (⟨hyperbolicSquare hr U, fun i _ hz => square_positive hr U i hz, hs,
    fun a z hz => square_compatible hr U a z hz.1 hz.2⟩ :
    Hermitian.Metric (SmoothCurves.line hr₁ (cotangent hr₁ 0)))

theorem sphere_norm (h : 2 < 2 * 0 + n) :
    (∀ i, ∀ z ∈ valid (stable_succ h) i, 0 < hyperbolicSquare h (genusZero_uniformizes h) i z) ∧
      ∀ a : Arrow (comparisons (stable_succ h)), ∀ z ∈
        (diagram (comparisons (stable_succ h))).overlap a,
        z ∈ valid (stable_succ h) a.i →
          hyperbolicSquare h (genusZero_uniformizes h) a.i z =
            Complex.normSq ((cotangent (stable_succ h) 0).changeFrame a z) *
              hyperbolicSquare h (genusZero_uniformizes h) a.j (a.branch.change z) :=
  ⟨fun i _ => square_positive h _ i, square_compatible h _⟩

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
