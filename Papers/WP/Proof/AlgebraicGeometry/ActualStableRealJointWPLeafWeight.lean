import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPLeafPull

/-! Log density from the actual vertical Chern coefficient of the upper cotangent metric. -/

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

def leafWeight (p : B) := Real.log (N.normSq (D).i ((L) p))

def leafLog : B → ℝ := nativeLog (leafWeight N hx S k)

theorem observed_valid {j : J₁} {t : Model d₁}
    [Smooth ((domains hr).curve i y).prestable.projection]
    {a : Point (base).prestable.curve}
    (hp : Patch.observes (j := i) (forget hr) j t y a)
    (ho : ∀ r, a ≠ (coords).point y ≫ (oldMark) r) : t ∈ valid hr₁ j := by
  obtain ⟨ht, α, ha⟩ := hp
  let b := (forget hr).fixed j ht α
  have hb : ∀ r, b.point ≠ (Y').prestable.marks r := by
    intro r h
    apply ho r
    rw [← ha]
    change b.point ≫ _ = _
    rw [h]
    exact pullback.lift_fst _ _ _
  have : IsIso b.contract := b.unchanged hb
  have hu : Smooth b.source.prestable.projection := by
    rw [← b.over_base]
    infer_instance
  change complexify d₁ ((complexify d₁).symm t) ∈ (domains hr₁ j).coordinates.domain ∧
    Smooth ((Q₁).curve j (complexify d₁ ((complexify d₁).symm t))).prestable.projection
  rw [ContinuousLinearEquiv.apply_symm_apply]
  exact ⟨((select hr).choose j).inside ht, hu⟩

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
