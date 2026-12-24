import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSeveralFourDifferential


/-! Divide the marked genus-zero horizontal curvature square by the positive vertical area. -/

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


theorem fourth_positive_ratio (hz : z ∈ ball (0 : ℂ) (S.disk k).small.r)
    (ho : ∀ t, (S.disk k).point z ≠ (Y).prestable.marks t) (u v : Model d₄) :
    0 < hessian K w₄ A₄ B₄ (x, z) ∧
      hessian K w₄ A₄ B₄ (x, z) * residual J₄ φ₄ u v (x, z) =
        -(π / 2) * twoTwo (hessian K w₄) (hessian K w₄) (hor u) (hor v) A₄ B₄ (x, z) := by
  have hd := ball_subset_closedBall (ball_subset_ball (S.disk k).small_lt.le hz)
  have he : ∀ᶠ p in 𝓝 (x, z), offSection hx S k p :=
    eventually_all.mpr fun t => S.avoids_mark R₄ hx D₄ (atlas h₄) (atlas h₅) k hd t (ho t)
  have hs := he.eventually_nhds.mp (leaf_regular_near N₄ U₄ hx S k
    (fun _ _ _ => rfl) hz)
  obtain ⟨f, hf, hg⟩ := extend_germ (hs.mono fun _ h => h.1)
  have hc : asComplex f =ᶠ[𝓝 (x, z)] asComplex φ₄ := hg.fun_comp Complex.ofReal
  have hq : Equation Z₄ (asComplex f) (x, z) := by
    refine ⟨Eventually.of_forall fun _ => asComplex_smooth hf.contDiffAt,
      Eventually.of_forall (fun _ => Complex.conj_ofReal _), ?_⟩
    filter_upwards [hs.self_of_nhds.2.2.2, mixed_germ hc Z₄ Z₄, hc] with p hp ht hp'
    rw [ht, hp, Liouville.area, Liouville.area, hp']
  have hw (a b : B) : hessian K w₄ a b (x, z) = -hessian K f a b (x, z) := by
    rw [fourth_hessian hx S k hz ho, total_germ hg]
  have hr : residual J₄ f u v (x, z) = residual J₄ φ₄ u v (x, z) :=
    congrArg Complex.im (geo_germ hc Z₄ (basePair J₄ u) (basePair J₄ v)).self_of_nhds
  have ha : K A₄ = B₄ := Prod.ext (map_zero (J₄)) (mul_one _)
  have hb : K B₄ = -A₄ := Prod.ext ((map_zero (J₄)).trans neg_zero.symm) Complex.I_mul_I
  have hh := hessian_rotate K hf A₄ A₄ (x := (x, z)) (by rw [ha, hb])
  have h₀ : pair K A₄ = Z₄ := Prod.ext rfl ha
  rw [ha, h₀, hq.2.2.self_of_nhds, area_ofReal, Complex.ofReal_re] at hh
  have hv : hessian K w₄ A₄ B₄ (x, z) = Real.exp (f (x, z)) / π := by
    rw [hw, hh, neg_div, neg_neg]
  have ht : 2 * π ^ 2 * twoTwo (hessian K w₄) (hessian K w₄) (hor u) (hor v) A₄ B₄ (x, z) =
      -4 * Real.exp (f (x, z)) * residual J₄ f u v (x, z) := by
    simp only [twoTwo, hw, neg_mul_neg]
    exact coefficient_square J₄ hf u v _ hq
  rw [hv, ← hr]
  refine ⟨by positivity, ?_⟩
  field_simp
  linear_combination ht / 2

end Drop.Several
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
