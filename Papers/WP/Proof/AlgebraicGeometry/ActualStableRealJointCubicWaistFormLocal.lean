import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicWaistFormAnalysis

/-! Local regularity and simple poles of the old-chart coefficient. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter WP.Geometry.Cohomology
open scoped Topology ContDiff Real ComplexConjugate

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory Set Forget Forget.Descent Pieces Pieces.Moving
open Collision (stable_succ dimension_succ)
open Collision.FibrePatch Forget.Fibre.System
open Physical Physical.SmoothCurves Physical.Holonomy.Goldman.Periods
namespace Drop.Genus

open WP.Geometry.Prestable Physical.Boundary Surface Surface.Sphere Forget.Fibre
open Physical.Liouville Moving.FibreIntegral Metric Surface.Variation Surface.Realizable

variable {g n : ℕ} (hr : 2 < 2 * g + n)
local notation "h₄" => stable_succ hr
local notation "h₅" => stable_succ h₄
local notation "d₄" => WP.dimension g (n + 1)
local notation "R₄" => comparisons h₄
local notation "D₄" => dimension_succ h₄
variable {i : Index (families (stable_succ hr))}
    {x : Model (WP.dimension g (n + 1))}
    (hx : x ∈ (source hr i).coordinates.domain)
    [Smooth ((domains (stable_succ hr)).curve i x).prestable.projection]
    (S : Forget.Fibre.System (forget (stable_succ hr))
      ((domains (stable_succ hr)).curve i x))
    (k : Fin S.size) {z : ℂ}
local notation "Y" => Pieces.curve (domains h₄) i x
local notation "h₀" => spin_domain hr hx
local notation "F" => forget hr
local notation "P₀" => domains hr
local notation "Q" => source hr
local notation "idx" => Projection.onIndex F i
local notation "m₀" => Projection.onChart F i
local notation "W" => Model (WP.dimension g n)
local notation "G₀" => StableMarkedFamilyOver.family (Pieces.family P₀ idx)
local notation "T" => PointedPrestableFamily.curve (StableMarkedCurveFamily.prestable G₀)
local notation "o₀" => LocalChart.point (FramedChart.coordinates (P₀ idx))
local notation "π₀" => PointedPrestableFamily.projection (StableMarkedCurveFamily.prestable G₀)
local notation "mk₀" => PointedPrestableFamily.marks (StableMarkedCurveFamily.prestable G₀)
local notation "p₀" => spinPosition hr (i := i)
local notation "H₀" => System.FamilyGerm (P := domains hr) (j := idx)
local notation "G" j:max => spinImage hr hx S j
local notation "H" j:max => Patch.familyPoint (S.patch j) R₄ h₀ D₄ (atlas h₄) (atlas h₅)
local notation "o₁" => LocalChart.point (FramedChart.coordinates (Q i))
local notation "G₁" => StableMarkedFamilyOver.family (Pieces.family Q i)
local notation "π₁" => PointedPrestableFamily.projection (StableMarkedCurveFamily.prestable G₁)
local notation "mk₁" => PointedPrestableFamily.marks (StableMarkedCurveFamily.prestable G₁)
local notation "j₁" => pullback.fst (π₁) (o₁ x)

variable {J : Model (WP.dimension g n) × ℂ →
      Point ((domains hr).family ((forget hr).onIndex i)).family.prestable.curve}
    {c : Point ((domains hr).family ((forget hr).onIndex i)).family.prestable.curve →
      Model (WP.dimension g n) × ℂ} {w : ℂ}

local notation "X" j:max => spinOldRead hr hx S j c
local notation "q" j:max => fibre_quadratic h₀ S j
local notation "Q₀" => spinOldForm hr hx S J c

variable {R : ℝ}

theorem spin_form_near (hz : z ∈ ball (0 : ℂ) (S.disk k).small.r)
    (hc : ∀ w ∈ ball (0 : ℂ) R, H₀ J c (m₀ x, w)) (hw : w ∈ ball (0 : ℂ) R)
    (he : (G k) (x, z) = J (m₀ x, w)) (v : Model d₄) :
    ∀ᶠ u in 𝓝 z, (Q₀) v ((X k) u) = (q k) v u / deriv (X k) u ^ 2 := by
  obtain ⟨ha,hb,_,h⟩ := spin_old_read hr hx S k hz (hc w hw) he
  have ht := ha.continuousAt.tendsto
  rw [hb] at ht
  filter_upwards [isOpen_ball.eventually_mem hz,h,
    ht.eventually (isOpen_ball.eventually_mem hw)] with u hu hu' hu₀
  exact spin_old_form hr hx S k hu (hc _ hu₀) hu' v

theorem spin_form_regular (hz : z ∈ ball (0 : ℂ) (S.disk k).small.r)
    (hc : ∀ w ∈ ball (0 : ℂ) R, H₀ J c (m₀ x, w)) (hw : w ∈ ball (0 : ℂ) R)
    (he : (G k) (x, z) = J (m₀ x, w))
    (ho : ∀ t, (S.disk k).point z ≠ (Y).prestable.marks t) (v : Model d₄) :
    AnalyticAt ℂ ((Q₀) v) w := by
  obtain ⟨ha,hb,hd,_⟩ := spin_old_read hr hx S k hz (hc w hw) he
  rw [← hb]
  apply spin_analytic_via ha hd
  refine ((spin_quadratic_off hr hx S k hz ho v).div
    (ha.deriv.pow 2) (pow_ne_zero _ hd)).congr ?_
  exact (spin_form_near hr hx S k hz hc hw he v).mono fun _ h => h.symm

theorem spin_form_pole (t : Fin (n + 1)) (ht : (S.disk k).point 0 = (Y).prestable.marks t)
    (hc : ∀ w ∈ ball (0 : ℂ) R, H₀ J c (m₀ x, w)) (hw : w ∈ ball (0 : ℂ) R)
    (he : (G k) (x, 0) = J (m₀ x, w)) (v : Model d₄) :
    ∃ B : ℂ → ℂ, AnalyticAt ℂ B w ∧ B w = fibre_residue h₀ S k v / deriv (X k) 0 ∧
      ∀ᶠ s in 𝓝 w, s ≠ w → B s = (s - w) * (Q₀) v s := by
  have hz : (0 : ℂ) ∈ ball (0 : ℂ) (S.disk k).small.r := mem_ball_self (S.disk k).small.pos
  obtain ⟨ha,hb,hd,_⟩ := spin_old_read hr hx S k hz (hc w hw) he
  rw [← hb,← fibre_extension_zero]
  refine spin_pole_via ha hd (fibre_extension_analytic h₀ S k t ht v 0 hz) ?_
  filter_upwards [spin_form_near hr hx S k hz hc hw he v] with u hu
  intro hn
  rw [hu,fibre_extension_ne h₀ S k v hn,mul_div_assoc]

end Drop.Genus
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
