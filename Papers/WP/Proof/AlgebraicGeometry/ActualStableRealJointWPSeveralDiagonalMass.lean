import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSeveralWeightedMass

/-! Diagonal integrability via a signed Green estimate on each punctured chart. -/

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
open Physical.Liouville Moving.FibreIntegral Metric
variable {qₙ : ℕ}
local notation "h₄" => (Surface.Sphere.Universal.stable_count qₙ)
local notation "h₅" => stable_succ h₄
local notation "N₄" => (markedSphereMetric h₄)
local notation "U₄" => genusZero_uniformizes h₄
local notation "d₄" => WP.dimension 0 (qₙ + 3)
local notation "d₅" => WP.dimension 0 ((qₙ + 3) + 1)
local notation "Q₅" => domains h₅
local notation "B" => Model d₄ × ℂ
local notation "R₄" => comparisons h₄
local notation "D₄" => dimension_succ h₄
variable {i : Index (families (Surface.Sphere.Universal.stable_count qₙ))}
    {x y : Model (WP.dimension 0 (qₙ + 3))}
local notation "Y" => Pieces.curve (domains h₄) i x
local notation "Y'" => Pieces.curve (domains h₄) i y
local notation "coords" => FramedChart.coordinates (domains h₄ i)
local notation "base" => StableMarkedFamilyOver.family (Pieces.family (domains h₄) i)
local notation "pr" => PointedPrestableFamily.projection (StableMarkedCurveFamily.prestable base)
local notation "oldMark" => PointedPrestableFamily.marks (StableMarkedCurveFamily.prestable base)
variable (hx : x ∈ (domains (Surface.Sphere.Universal.stable_count qₙ) i).coordinates.domain)
    [Smooth ((domains (Surface.Sphere.Universal.stable_count qₙ)).curve i x).prestable.projection]
    (S : Forget.Fibre.System (forget (Surface.Sphere.Universal.stable_count qₙ)) ((domains
      (Surface.Sphere.Universal.stable_count qₙ)).curve i x))
    (k : Fin S.size) {z : ℂ}
local notation "D" => System.patch S k
local notation "L" => Patch.sheet (j := i) (x := x) (D) R₄ hx D₄ (atlas h₄) (atlas h₅)
local notation "H" => Patch.familyPoint (j := i) (x := x) (D) R₄ hx D₄ (atlas h₄) (atlas h₅)
local notation "G" p:max => Pieces.curve (domains h₅) (Patch.i (D)) ((L) p)

local notation "K" => prodJ (Hermitian.J d₄)


local notation "J₄" => Hermitian.J d₄
local notation "A₄" => ver (Model d₄) 1
local notation "B₄" => ver (Model d₄) Complex.I
local notation "Z₄" => (A₄, B₄)
local notation "φ₄" => leafLog N₄ hx S k
local notation "w₄" => leafWeight N₄ hx S k



open Puncture
local notation "R₅" b:max c:max => Relative.restrict x (residual J₄ φ₄ b c)
local notation "tr₅" b:max c:max z:max =>
  traceWedge (deformation J₄ φ₄ b (x, z)) (deformation J₄ φ₄ c (x, z))
local notation "wt₅" => S.weight k k

theorem fourth_diagonal_mass (u : Model d₄)
    (hf : ∀ z ∈ tsupport (wt₅), z ≠ 0 → ∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ (R₅ u(J₄ u)) y)
    (hi : ∃ r > 0, IntegrableOn (fun z => (radialScale z)⁻¹ * (R₅ u(J₄ u)) z)
      (ball (0 : ℂ) r))
    (ht : Integrable (fun z => (wt₅) z * (Real.exp (φ₄ (x, z)) * (R₅ u(J₄ u)) z))) :
    Integrable (fun z => (wt₅) z * Plane.dd (R₅ u(J₄ u)) z) ∧
      Integrable (fun z => (wt₅) z * (tr₅ u(J₄ u) z)) := by
  suffices h : Integrable (fun z => (wt₅) z * Plane.dd (R₅ u(J₄ u)) z) from
    ⟨h, fourth_trace_mass hx S k u (J₄ u) ht h⟩
  refine upper_green ⟨S.weight_smooth k k, S.weight_compact k⟩ hf hi
    (ht.const_mul (-4 / (4 * π))) ?_
  intro z hn
  by_cases h : (wt₅) z = 0
  · simp [h]
  have hz := S.weight_inner k (subset_tsupport _ h)
  have ho := fun t (ht : (S.disk k).point z = (Y).prestable.marks t) =>
    hn ((S.patch k).isolated z
      (ball_subset_closedBall (ball_subset_ball (S.disk k).small_lt.le hz)) t ht)
  have hw : 0 ≤ (wt₅) z := by
    rw [System.weight, System.total]
    exact mul_nonneg (S.disk k).pad.nonneg (div_nonneg
      ((S.disk k).cutoff_nonneg _) (Finset.sum_nonneg fun j _ => (S.disk j).cutoff_nonneg _))
  have hq : 0 ≤ (tr₅ u(J₄ u) z) := by
    rw [fourth_diagonal hx S k hz ho]
    exact mul_nonneg (by positivity) (Complex.normSq_nonneg _)
  apply le_of_mul_le_mul_left _ (show 0 < 4 * π by positivity)
  rw [fourth_weighted_mass hx S k u (J₄ u) hn]
  apply (sub_le_self _ (mul_nonneg hw hq)).trans
  apply le_of_eq
  field_simp

end Drop.Several
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
