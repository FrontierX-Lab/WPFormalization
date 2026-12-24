import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCurvatureFibreAlone

/-! Extend smooth germs agreeing away from the marked disk centres to a relative field. -/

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

theorem patch_field (f : Fin S.size → B → ℝ)
    (hf : ∀ a z, z ∈ closedBall (0 : ℂ) (S.disk a).r →
      ∀ᶠ p in 𝓝 (x, z), ContDiffAt ℝ ∞ (f a) p)
    (he : ∀ a b, a ≠ b → ∀ z ∈ ((χ₄).change a b).coord.source,
      f a =ᶠ[𝓝 (x, z)] f b ∘ ((χ₄).change a b).F) :
    ∃ s : Relative.Field (χ₄), ∀ a z, z ∈ closedBall (0 : ℂ) (S.disk a).r →
      s.val a =ᶠ[𝓝 (x, z)] f a := by
  have aux (a : Fin S.size) : ∃ g : B → ℝ, ContDiff ℝ ∞ g ∧
      ∀ z ∈ closedBall (0 : ℂ) (S.disk a).r, g =ᶠ[𝓝 (x, z)] f a := by
    have hc := (isCompact_singleton (x := x)).prod (isCompact_closedBall (0 : ℂ) (S.disk a).r)
    obtain ⟨g, hg, _, heq⟩ := Relative.local_extension hc (f a) (by
      rintro ⟨w, z⟩ ⟨hw, hz⟩
      change w = x at hw
      subst w
      exact hf a z hz)
    exact ⟨g, hg, fun z hz => heq _ ⟨rfl, hz⟩⟩
  choose g hg heq using aux
  refine ⟨⟨g, hg, ?_⟩, heq⟩
  intro a b z hz
  have hd := (Motion.expand a b hz).1
  by_cases h : a = b
  · subst b
    filter_upwards [cover_self hx S a hd.1] with p hp
    exact congrArg (g a) hp.symm
  obtain ⟨ht, h'⟩ := (S.disk a).moves (S.disk b) hd
  have hc := ((S.patch a).cross_overlap (S.patch b) R₄ hx D₄ (atlas h₄)
    (atlas h₅) hd).1.continuousAt.tendsto
  rw [(S.patch a).cross_at (S.patch b) R₄ hx D₄ (atlas h₄) (atlas h₅)
    (ball_subset_closedBall hd.1) (ball_subset_closedBall ht) h'] at hc
  filter_upwards [heq a z (ball_subset_closedBall hd.1),
    hc.eventually (heq b _ (ball_subset_closedBall ht)), he a b h z hz] with p hu hv hp
  exact hu.trans (hp.trans hv.symm)

end Drop.Several
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
