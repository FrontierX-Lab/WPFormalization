import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCurvatureSplit
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCurvatureRatio
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPLeafFourResidual

/-! A neighbourhood of each mark disjoint from every other patch. -/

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
namespace Drop.Several

attribute [local instance] finiteType
local notation "hr₁" => stable_succ hr
local notation "V" => RealModel (WP.dimension g n)
local notation "Idx" => Index (families hr)
local notation "d₀" => WP.dimension g n
local notation "c₀" => complexify d₀
local notation "R₀" => comparisons hr
local notation "D₀" => dimension_succ hr

open scoped Real

open WP.Geometry.Prestable Physical.Boundary Surface Surface.Sphere Forget.Fibre
open Physical.Liouville Moving.FibreIntegral Metric Surface.Sphere.Universal
variable {qₙ : ℕ}
local notation "h₄" => stable_count qₙ
local notation "h₅" => stable_count (qₙ + 1)
local notation "U₄" => genusZero_uniformizes h₄
local notation "d₄" => WP.dimension 0 (qₙ + 3)
local notation "d₅" => WP.dimension 0 (qₙ + 4)
local notation "Q₅" => domains h₅
local notation "B" => Model d₄ × ℂ
local notation "R₄" => comparisons h₄
local notation "D₄" => dimension_succ h₄
variable {i : Index (families (stable_count qₙ))}
    {x y : Model (WP.dimension 0 (qₙ + 3))}
local notation "Y" => Pieces.curve (domains h₄) i x
local notation "Y'" => Pieces.curve (domains h₄) i y
local notation "coords" => FramedChart.coordinates (domains h₄ i)
local notation "base" => StableMarkedFamilyOver.family (Pieces.family (domains h₄) i)
local notation "pr" => PointedPrestableFamily.projection (StableMarkedCurveFamily.prestable base)
local notation "oldMark" => PointedPrestableFamily.marks (StableMarkedCurveFamily.prestable base)
variable (hx : x ∈ (domains (stable_count qₙ) i).coordinates.domain)
    [Smooth ((domains (stable_count qₙ)).curve i x).prestable.projection]
    (S : Forget.Fibre.System (forget (stable_count qₙ)) ((domains (stable_count qₙ)).curve i x))
    (k : Fin S.size) {z : ℂ}
local notation "D" => System.patch S k
local notation "L" => Patch.sheet (D) R₄ hx D₄ (atlas h₄) (atlas h₅)
local notation "H" => Patch.familyPoint (D) R₄ hx D₄ (atlas h₄) (atlas h₅)
local notation "G" p:max => Pieces.curve (domains h₅) (Patch.i (D)) ((L) p)

local notation "K" => prodJ (Hermitian.J d₄)


local notation "J₄" => Hermitian.J d₄
local notation "A₄" => ver (Model d₄) 1
local notation "B₄" => ver (Model d₄) Complex.I
local notation "Z₄" => (A₄, B₄)
local notation "φ₄" => leafLog (markedSphereMetric h₄) hx S k
local notation "w₄" => leafWeight (markedSphereMetric h₄) hx S k


variable (l : Fin S.size)
local notation "χ₄" => S.familyCover R₄ hx D₄ (atlas h₄) (atlas h₅)
local notation "T₄" => Relative.Cover.change (χ₄) k l
local notation "F₄" => Relative.Change.F (T₄)
local notation "L₁" => Patch.sheet (S.patch l) R₄ hx D₄ (atlas h₄) (atlas h₅)
local notation "H₁" => Patch.familyPoint (S.patch l) R₄ hx D₄ (atlas h₄) (atlas h₅)
local notation "w₁" => leafWeight (markedSphereMetric h₄) hx S l
local notation "φ₁" => leafLog (markedSphereMetric h₄) hx S l

omit [Smooth ((domains (stable_count qₙ)).curve i x).prestable.projection] in
theorem mark_alone (t : Fin (qₙ + 3)) (hm : (S.disk k).point 0 = (Y).prestable.marks t) :
    ∀ᶠ z in 𝓝 (0 : ℂ), ∀ l, l ≠ k →
      z ∉ ((S.disk k).small.change (S.disk l).small).source := by
  let _ := (Y).prestable.proper
  apply eventually_all.mpr
  intro l
  by_cases h : l = k
  · exact Eventually.of_forall fun _ hn => (hn h).elim
  have hs : ∀ y ∈ closedBall (0 : ℂ) (S.disk l).r,
      (S.disk k).point 0 ≠ (S.disk l).point y := by
    intro y hy he
    have hy' := (S.patch l).isolated y hy t (he.symm.trans hm)
    subst y
    exact h (S.distinct he.symm)
  have ha := (S.disk k).avoid (S.disk l) (mem_closedBall_self (S.disk k).pos.le)
    (isCompact_closedBall _ _) (Subset.rfl) hs
  filter_upwards [ha] with z hz _ ho
  obtain ⟨hw, he⟩ := (S.disk k).moves (S.disk l) (Motion.expand k l ho).1
  exact hz _ (ball_subset_closedBall hw) he

theorem cover_self (hz : z ∈ ball (0 : ℂ) (S.disk k).r) :
    ((χ₄).change k k).F =ᶠ[𝓝 (x, z)] id := by
  have ht := ball_subset_closedBall hz
  filter_upwards [(D).cross_near (D) R₄ hx D₄ (atlas h₄) (atlas h₅) ht ht rfl,
    (D).recover_near R₄ hx D₄ (atlas h₄) (atlas h₅) ht] with p hp hq
  exact hp.symm.trans hq

end Drop.Several
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
