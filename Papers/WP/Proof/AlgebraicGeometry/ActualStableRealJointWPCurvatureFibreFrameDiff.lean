import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCurvatureFibreAlone
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSeveralFourOverlap

/-! The actual logarithmic metric difference glues off the marked sections. -/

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

variable (m : SourceMetric (stable_count qₙ))
local notation "m₄" => logMetric m (Patch.i (D)) ∘ (L)

def frameDiff (p : B) : ℝ := w₄ p - (m₄) p

local notation "F₀" a:max => frameDiff hx S a m

theorem frame_overlap (hz : z ∈ (T₄).coord.source)
    (ho : ∀ t, (S.disk k).point z ≠ (Y).prestable.marks t) :
    F₀ k =ᶠ[𝓝 (x, z)] (F₀ l) ∘ (F₄) := by
  obtain ⟨hf, hv, _⟩ := fourth_sheet hx S k hz.1 ho
  have hg := fourth_sheet hx S l ((T₄).coord.map_source hz).1
    (fourth_on_overlap hx S k l hz ho)
  rw [← (T₄).fibre z hz] at hg
  have ht : AnalyticAt ℂ (F₄) (x, z) :=
    ((S.patch k).cross_overlap (S.patch l) R₄ hx D₄ (atlas h₄) (atlas h₅)
      (System.Motion.expand k l hz).1).1
  obtain ⟨a, hi, hj, ha, he⟩ :=
    (D).branch_near R₄ hx D₄ (atlas h₄) (atlas h₅) (S.patch l) (arrows h₄)
      (Motion.expand k l hz).1
  obtain ⟨j, hu, hv'⟩ := ((approximation_agrees (markedSphereMetric h₄) _ hv).and
    (approximation_agrees (markedSphereMetric h₄) _ hg.2.1)).exists
  let d := approximation (markedSphereMetric h₄) j
  filter_upwards [he, hf.continuousAt.eventually hu,
    (hg.1.comp ht).continuousAt.eventually hv',
    hf.continuousAt.eventually (a.branch.change.open_source.eventually_mem ha)]
    with p hp hp' hq hb
  let y := (L) p
  have hu' : a.branch.change y = (L₁) ((F₄) p) := hp
  have h (b : SourceMetric h₄) : b.normSq a.i y =
      Complex.normSq ((line (arrows h₄) 0).changeFrame a y) *
        b.normSq a.j (a.branch.change y) := b.compatible a _ hb
  change Real.log ((markedSphereMetric h₄).normSq (D).i y) - Real.log (m.normSq (D).i y) =
    Real.log ((markedSphereMetric h₄).normSq (S.patch l).i ((L₁) ((F₄) p))) -
    Real.log (m.normSq (S.patch l).i ((L₁) ((F₄) p)))
  change d.normSq (D).i y = _ at hp'
  change d.normSq (S.patch l).i ((L₁) ((F₄) p)) =
    (markedSphereMetric h₄).normSq (S.patch l).i ((L₁) ((F₄) p)) at hq
  rw [← hp', ← hq, ← hi, ← hj, ← hu', h, h, Real.log_mul
    ((Complex.normSq_pos.mpr ((line (arrows h₄) 0).nonzero _ y hb)).ne')
    (d.positive _ _ (a.branch.target (a.branch.change.map_source hb))).ne',
    Real.log_mul ((Complex.normSq_pos.mpr ((line (arrows h₄) 0).nonzero _ y hb)).ne')
      (m.positive _ _ (a.branch.target (a.branch.change.map_source hb))).ne',
    add_sub_add_left_eq_sub]

end Drop.Several
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
