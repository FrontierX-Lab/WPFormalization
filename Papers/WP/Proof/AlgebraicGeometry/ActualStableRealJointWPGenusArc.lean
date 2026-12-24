import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPGenusRead

/-! An exact local formula for the actual hyperbolic source metric. -/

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
namespace Drop.Genus

attribute [local instance] finiteType
local notation "hr₁" => stable_succ hr
local notation "V" => RealModel (WP.dimension g n)
local notation "Idx" => Index (families hr)
local notation "d₀" => WP.dimension g n
local notation "c₀" => complexify d₀
local notation "R₀" => comparisons hr
local notation "D₀" => dimension_succ hr

open scoped Real

open WP.Geometry.Prestable Physical.Boundary Surface Forget.Fibre
open Physical.Liouville Moving.FibreIntegral Metric
variable {hr}
local notation "h₄" => hr
local notation "h₅" => stable_succ hr
local notation "U₄" => uniformizes h₄
local notation "d₄" => WP.dimension g n
local notation "d₅" => WP.dimension g (n + 1)
local notation "Q₅" => domains h₅
local notation "B" => Model d₄ × ℂ
local notation "R₄" => comparisons h₄
local notation "D₄" => dimension_succ h₄
variable {i : Index (families hr)}
    {x y : Model (WP.dimension g n)}
local notation "Y" => Pieces.curve (domains h₄) i x
local notation "Y'" => Pieces.curve (domains h₄) i y
local notation "coords" => FramedChart.coordinates (domains h₄ i)
local notation "base" => StableMarkedFamilyOver.family (Pieces.family (domains h₄) i)
local notation "pr" => PointedPrestableFamily.projection (StableMarkedCurveFamily.prestable base)
local notation "oldMark" => PointedPrestableFamily.marks (StableMarkedCurveFamily.prestable base)
variable (hx : x ∈ (domains hr i).coordinates.domain)
    [Smooth ((domains hr).curve i x).prestable.projection]
    (S : Forget.Fibre.System (forget hr) ((domains hr).curve i x))
    (k : Fin S.size) {z : ℂ}
local notation "D" => System.patch S k
local notation "L" => Patch.sheet (D) R₄ hx D₄ (atlas h₄) (atlas h₅)
local notation "H" => Patch.familyPoint (D) R₄ hx D₄ (atlas h₄) (atlas h₅)
local notation "G" p:max => Pieces.curve (domains h₅) (Patch.i (D)) ((L) p)

local notation "Fr" p:max => Surface.fibreFrame
  (LocalChart.point (FramedChart.coordinates ((Q₅) (Patch.i (D)))) ((L) p))
  (FramedChart.frames ((Q₅) (Patch.i (D))) 0)

open Surface.Variation Deligne
local notation "X" q:max => Pieces.curve (domains hr) i (Prod.fst q)
local notation "K" => Patch.recover (D) R₄ hx D₄ (atlas h₄) (atlas h₅)
local notation "J" => Patch.i (D)
local notation "F" => forget hr
local notation "A" => Arrow.branch (Patch.gate (D) R₄ hx)
local notation "T" p:max => Projection.onChart (forget hr) (J) ((L) p)
local notation "π₀" q:max => pullback.fst pr (LocalChart.point coords (Prod.fst q))
local notation "fst₁" q:max => pullback.fst
  (PointedPrestableFamily.projection
    (StableMarkedCurveFamily.prestable (StableMarkedFamilyOver.family (Pieces.family (Q₅) (J)))))
  (LocalChart.point (FramedChart.coordinates ((Q₅) (J))) ((L) q))

def ArcOn (p : B) (c : ℂ) (f : ℂ → ℂ) : Prop :=
  ∃ (_ : Smooth (G p).prestable.projection) (m : retainedCurve hr (G p) ⟶ (X p))
    (b : AtMark (G p)) (l : Retained.Chart (G p) 0) (t : ℂ → ℂ),
    t 0 = 0 ∧ AnalyticAt ℂ t 0 ∧ c * b.frameValue l (Fr p) * deriv t 0 = 1 ∧
    f 0 = p.2 ∧ AnalyticAt ℂ f 0 ∧
    ∀ᶠ w in 𝓝 0, b.D.point (t w) ≫ m.iso.hom ≫ π₀ p = (H) (p.1,f w)

def Covers (p : B) : Prop :=
  (L) p ∈ (source hr (J)).coordinates.domain ∧
    (D).liftable R₄ hx ((L) p) ∧ T p ∈ (A).change.source ∧ (A).change (T p) = p.1

theorem covers (hz : z ∈ ball (0 : ℂ) (S.disk k).small.r) :
    ∀ᶠ q in 𝓝 (x,z), Covers hx S k q := by
  have hd := ball_subset_closedBall (ball_subset_ball (S.disk k).small_lt.le hz)
  obtain ⟨ha,ht⟩ := (D).sheet_near R₄ hx D₄ (atlas h₄) (atlas h₅) hd
  have hl := ha.continuousAt.tendsto
  rw [(D).sheet_at R₄ hx D₄ (atlas h₄) (atlas h₅) hd] at hl
  filter_upwards [ht,hl.eventually ((D).passage R₄ hx hd)] with q hq h
  exact ⟨hq.1,h.1,h.2,hq.2.2.1⟩

theorem arc_map {p : B} (h : Covers hx S k p)
    [Smooth (X p).prestable.projection] [Smooth (G p).prestable.projection]
    (ho : offSection hx S k p) :
    ∃ m : retainedCurve hr (G p) ⟶ (X p),
      m.iso.hom = ((F).fixed (J) h.1 (via (D) R₄ hx h.2.2.1 h.2.2.2)).contract := by
  let B' := (F).fixed (J) h.1 (via (D) R₄ hx h.2.2.1 h.2.2.2)
  have he : B'.point ≫ π₀ p = (H) p :=
    via_point (D) R₄ hx h.1 h.2.1 h.2.2.1 h.2.2.2
  have hi : IsIso B'.contract := B'.unchanged (by
    intro r h'
    apply ho r
    rw [← he,h']
    exact pullback.lift_fst _ _ _)
  exact ⟨⟨asIso B'.contract,B'.over_base,B'.marks⟩,rfl⟩

end Drop.Genus
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
