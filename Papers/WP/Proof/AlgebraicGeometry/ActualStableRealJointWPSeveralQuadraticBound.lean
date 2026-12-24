import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSeveralQuadraticHol
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereMarkedIntegrable
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSeveralQuadraticMass
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCuspGeoMass


/-! A simple-pole bound and the logarithmic estimate for the true leaf energy. -/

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

theorem fourth_quadratic_bound (t : Fin (qₙ + 3)) (ht : (S.disk k).point 0 = (Y).prestable.marks t)
    (u : Model d₄) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ z in 𝓝[≠] (0 : ℂ),
      ‖z‖ * (Real.exp (φ₄ (x, z)) * ‖tangent J₄ φ₄ u (x, z)‖) ≤ C := by
  obtain ⟨r, hr, hi⟩ := fourth_quadratic_integrable hx S k t ht u
  have hs := (S.disk k).small.pos
  have ha (w) (hw : w ∈ ball (0 : ℂ) (min r (S.disk k).small.r)) (hn : w ≠ 0) :=
    fourth_quadratic_analytic hx S k u (ball_subset_ball (min_le_right _ _) hw) hn
  have hm : IntegrableOn (fun w => ‖fourth_quadratic hx S k u w‖)
      (ball 0 (min r (S.disk k).small.r)) := by
    simp_rw [fourth_quadratic_norm]
    exact hi.mono_set (ball_subset_ball (min_le_left _ _))
  simpa only [fourth_quadratic_norm] using weighted_pole (lt_min hr hs) ha hm

theorem fourth_leaf_scale (t : Fin (qₙ + 3)) (ht : (S.disk k).point 0 = (Y).prestable.marks t) :
    ∀ᶠ z in 𝓝[≠] (0 : ℂ), 1 ≤ 4 * Real.exp (φ₄ (x, z)) * (‖z‖ * Real.log ‖z‖) ^ 2 := by
  obtain ⟨σ, ha, hz, he, ho⟩ := leaf_section hx S k t ht
  have hh := centred_cusp N₄ U₄ hx S k σ ha hz ho (fun _ _ _ => rfl) t he
  have hc := scale_comparison hh.self_of_nhds
  filter_upwards [hc.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z hw hn
  have hn' : z ≠ 0 := hn
  obtain ⟨hp, _, hq⟩ := hw hn'
  have hv := (inv_le_iff_one_le_mul₀ hp).mp hq
  simpa [centredLog, hn', hz, radialScale, mul_comm] using hv

theorem fourth_trace_growth (t : Fin (qₙ + 3)) (ht : (S.disk k).point 0 = (Y).prestable.marks t)
    (u : Model d₄) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ z in 𝓝[≠] (0 : ℂ),
      traceWedge (deformation J₄ φ₄ u (x, z)) (deformation J₄ φ₄ (J₄ u) (x, z)) ≤
        (C * (1 + |Real.log ‖z‖|)) ^ 2 := by
  obtain ⟨C, hC, h⟩ := fourth_quadratic_bound hx S k t ht u
  refine ⟨4 * C, by positivity, ?_⟩
  filter_upwards [h, fourth_leaf_scale hx S k t ht,
    mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0 : ℂ) (S.disk k).small.pos),
    self_mem_nhdsWithin] with z h₁ h₂ hz hn
  have hd := ball_subset_closedBall (ball_subset_ball (S.disk k).small_lt.le hz)
  have ho := fun j (hp : (S.disk k).point z = (Y).prestable.marks j) =>
    (show z ≠ 0 from hn) ((S.patch k).isolated z hd j hp)
  rw [fourth_diagonal hx S k hz ho, Complex.normSq_eq_norm_sq]
  calc
    _ ≤ 4 * Real.exp (φ₄ (x, z)) * ‖tangent J₄ φ₄ u (x, z)‖ ^ 2 *
        (4 * Real.exp (φ₄ (x, z)) * (‖z‖ * Real.log ‖z‖) ^ 2) :=
      le_mul_of_one_le_right (by positivity) h₂
    _ = (4 * (‖z‖ * (Real.exp (φ₄ (x, z)) * ‖tangent J₄ φ₄ u (x, z)‖)) *
        |Real.log ‖z‖|) ^ 2 := by simp only [mul_pow, sq_abs]; ring
    _ ≤ _ := by gcongr; exact le_add_of_nonneg_left zero_le_one

end Drop.Several
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
