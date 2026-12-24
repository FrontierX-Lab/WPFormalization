import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPLeafCuspPull

/-! Centring the moving logarithmic potential at its unique old section. -/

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


open WP.Geometry.Prestable Physical.Boundary Surface Forget.Fibre Physical.Liouville
  Moving.FibreIntegral Metric

local notation "d₁" => WP.dimension g (n + 1)
local notation "R₁" => comparisons hr₁
local notation "J₁" => Index (families hr₁)
local notation "Q₁" => domains hr₁

variable {hr} (N : InteriorSource hr) (U : UniformizesCurves hr)
    {i : Index (families hr)} {x y : Model (WP.dimension g n)}
local notation "Y" => Pieces.curve (domains hr) i x
local notation "Y'" => Pieces.curve (domains hr) i y
local notation "B" => Model d₀ × ℂ
local notation "coords" => FramedChart.coordinates (domains hr i)
local notation "base" => StableMarkedFamilyOver.family (Pieces.family (domains hr) i)
local notation "oldMark" => PointedPrestableFamily.marks (StableMarkedCurveFamily.prestable base)
local notation "Z" => (ver (Model d₀) 1, ver (Model d₀) Complex.I)
variable (hx : x ∈ (domains hr i).coordinates.domain)
    [Smooth ((domains hr).curve i x).prestable.projection]
    (S : Forget.Fibre.System (forget hr) ((domains hr).curve i x))
    (k : Fin S.size) {z : ℂ}
local notation "D" => System.patch S k
local notation "L" => Patch.sheet (D) R₀ hx D₀ (atlas hr) (atlas hr₁)
local notation "H" => Patch.familyPoint (D) R₀ hx D₀ (atlas hr) (atlas hr₁)

include hx in
theorem leaf_section (t : Fin n) (hm : (S.disk k).point 0 = (Y).prestable.marks t) :
    ∃ σ : Model d₀ → ℂ, AnalyticAt ℂ σ x ∧ σ x = 0 ∧
      (∀ᶠ y in 𝓝 x, (H) (y, σ y) = (coords).point y ≫ (oldMark) t) ∧
      ∀ᶠ p in 𝓝 (x, (0 : ℂ)), p.2 ≠ σ p.1 → offSection hx S k p := by
  obtain ⟨σ, ha, hz, he, hu⟩ := S.section_location R₀ hx D₀ (atlas hr) (atlas hr₁) k t hm
  refine ⟨σ, ha, hz, he, ?_⟩
  have h : ∀ᶠ p in 𝓝 (x, (0 : ℂ)), ∀ j, (H) p = (coords).point p.1 ≫ (oldMark) j →
      p.2 = σ p.1 := by
    apply eventually_all.mpr
    intro j
    by_cases hj : t = j
    · subst j
      exact hu
    have h₀ : (0 : ℂ) ∈ closedBall 0 (S.disk k).r := mem_closedBall_self (S.disk k).pos.le
    have hn : (S.disk k).point 0 ≠ (Y).prestable.marks j := by
      intro h
      let o := IsLocalRing.closedPoint ℂ
      exact Set.disjoint_left.mp ((Y).prestable.disjoint hj) (Set.mem_range_self o)
        ⟨o, congrArg (fun u => u o) (h.symm.trans hm)⟩
    filter_upwards [S.avoids_mark R₀ hx D₀ (atlas hr) (atlas hr₁) k h₀ j hn] with p hp hp'
    exact (hp hp').elim
  exact h.mono fun _ hp hn j he' => hn (hp j he')

def centredLog (σ : Model d₀ → ℂ) (p : B) : ℝ := by
  classical
  exact if p.2 = 0 then 0 else leafLog N hx S k (p.1, σ p.1 + p.2)

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
