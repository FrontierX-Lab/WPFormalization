import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSeveralFourResidual
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointLiouvilleClosed


/-! The analytic quadratic differential dual to the actual marked variation. -/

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


open scoped ComplexConjugate

def fourth_quadratic (u : Model d₄) (z : ℂ) : ℂ :=
  conj (area (asComplex φ₄) (x, z) * tangent J₄ φ₄ u (x, z))

theorem fourth_quadratic_norm (u : Model d₄) (z : ℂ) :
    ‖fourth_quadratic hx S k u z‖ =
      Real.exp (φ₄ (x, z)) * ‖tangent J₄ φ₄ u (x, z)‖ := by
  rw [fourth_quadratic, Complex.norm_conj, norm_mul, area_ofReal, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le]

theorem fourth_quadratic_diff (u : Model d₄) (hz : z ∈ ball (0 : ℂ) (S.disk k).small.r)
    (hn : z ≠ 0) : DifferentiableAt ℂ (fourth_quadratic hx S k u) z := by
  have hd := ball_subset_closedBall (ball_subset_ball (S.disk k).small_lt.le hz)
  have ho := fun t (ht : (S.disk k).point z = (Y).prestable.marks t) => hn ((S.patch k).isolated z
    hd t ht)
  have he : ∀ᶠ p in 𝓝 (x, z), offSection hx S k p :=
    eventually_all.mpr fun t => S.avoids_mark R₄ hx D₄ (atlas h₄) (atlas h₅) k hd t (ho t)
  have h := ((leaf_regular_near N₄ U₄ hx S k
    (fun _ _ _ => rfl) hz).self_of_nhds he).2
  let f := asComplex φ₄
  let m := tangent J₄ φ₄ u
  let g := area f * m
  have hm : SmoothAt m (x, z) := dz_smooth (lift_smooth h.smooth Z₄ (basePair J₄ u)) _
  have hf : SmoothAt (area f) (x, z) := h.smooth.cexp
  have hg : SmoothAt g (x, z) := hf.mul hm
  have hq : dz Z₄ g (x, z) = 0 := by
    have ht : dz Z₄ m (x, z) + m (x, z) * dz Z₄ f (x, z) = 0 :=
      mu_harmonic h (basePair J₄ u)
    rw [dz_mul Z₄ hf hm]
    unfold Liouville.area
    rw [dz_exp _ h.smooth]
    linear_combination Complex.exp (f (x, z)) * ht
  have hv : dz (Liouville.mirror Z₄) (cc g) (x, z) = 0 := by
    rw [dz_cc _ hg, show Liouville.mirror (Liouville.mirror Z₄) = Z₄ by
      simp [Liouville.mirror], hq, map_zero]
  have hc : SmoothAt (cc g) (x, z) := Complex.conjCLE.contDiff.contDiffAt.comp _ hg
  have h₁ : HasFDerivAt (fun w : ℂ => (x, w)) (ContinuousLinearMap.inr ℝ (Model d₄) ℂ) z :=
    (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
  have ht := (hc.differentiableAt (by simp)).hasFDerivAt.comp z h₁
  apply WP.Analysis.PlanarRegularity.differentiableAt_of_dbar_eq_zero ht.differentiableAt
  unfold WP.Analysis.PlanarRegularity.dbar
  rw [ht.fderiv]
  change rd A₄ (cc g) (x, z) + Complex.I * rd B₄ (cc g) (x, z) = _
  rw [rd_fibre, rd_fibre, hv, mul_zero, mul_zero, add_zero, add_zero, one_mul,
    ← mul_assoc, Complex.I_mul_I, neg_one_mul, add_neg_cancel]

theorem fourth_quadratic_analytic (u : Model d₄) (hz : z ∈ ball (0 : ℂ) (S.disk k).small.r)
    (hn : z ≠ 0) : AnalyticAt ℂ (fourth_quadratic hx S k u) z := by
  exact DifferentiableOn.analyticAt
    (s := ball (0 : ℂ) (S.disk k).small.r ∩ {0}ᶜ)
    (fun _ hp => (fourth_quadratic_diff hx S k u hp.1 hp.2).differentiableWithinAt)
    (inter_mem (isOpen_ball.mem_nhds hz) (isOpen_compl_singleton.mem_nhds hn))

end Drop.Several
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
