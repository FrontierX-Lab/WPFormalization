import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCurvatureFibreClipField

/-! Assemble the clipped ratio on all moving charts. -/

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
local notation "F₀" a:max => frameDiff hx S a m

theorem clipped_field (q : Fin S.size → B → ℝ) (hq : ∀ a, MarkClip S a (q a)) :
    ∃ f : Relative.Field (χ₄), ∀ a z, z ∈ closedBall (0 : ℂ) (S.disk a).r →
      f.val a =ᶠ[𝓝 (x, z)] q a * F₀ a := by
  refine patch_field hx S (fun a => q a * F₀ a) ?_ ?_
  · intro a z hz
    by_cases h : ∃ t, (S.disk a).point z = (Y).prestable.marks t
    · obtain ⟨t, ht⟩ := h
      have he := (S.patch a).isolated z hz t ht
      subst z
      filter_upwards [((hq a).2.1 t ht).eventually_nhds] with p hp
      apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [hp] with y hy
      exact (congrArg (· * (F₀ a) y) hy).trans (zero_mul _)
    filter_upwards [(hq a).1 z hz,
      frame_smooth hx S a m hz (fun t ht => h ⟨t, ht⟩)] with p hp hf
    exact hp.mul hf
  intro a b h z hz
  have ho (t) (ht : (S.disk a).point z = (Y).prestable.marks t) : False := by
    have hd := (Motion.expand a b hz).1
    have hz' := (S.patch a).isolated z (ball_subset_closedBall hd.1) t ht
    subst z
    exact (mark_alone S a t ht).self_of_nhds b h.symm hz
  let T := (χ₄).change a b
  have hu := (hq b).2.2 a h.symm (T.coord z) (T.coord.map_source hz)
  rw [← T.fibre z hz] at hu
  have hc := (T.smooth z hz).self_of_nhds.continuousAt
  filter_upwards [(hq a).2.2 b h z hz, hc.eventually hu,
    frame_overlap hx S a b m hz ho] with p ha hb he
  exact congrArg₂ (· * ·) (ha.trans hb.symm) he

end Drop.Several
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
