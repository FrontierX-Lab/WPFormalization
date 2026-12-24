import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicWaistFormLocal

/-! The only possible poles in the old disk are the two geometric marked points. -/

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

local notation "Q₀" => spinOldForm hr hx S J c

theorem spin_image_mark (t : Fin (n + 1)) (ht : (S.disk k).point 0 = (Y).prestable.marks t) :
    (G k) (x, 0) = (F).total i x (o₁ x ≫ mk₁ t) := by
  let B := (F).fixed i hx (𝟙 _)
  rw [spin_image_at hr hx S k (mem_ball_self (S.disk k).small.pos),ht]
  exact congrArg ((F).total i x)
    (cartesianMarks_fst _ B.x _ B.A.family.prestable.section_eq t)

theorem spin_old_regular (t : Fin n) {R : ℝ} {U B : ℂ}
    (hc : ∀ w ∈ ball (0 : ℂ) R, H₀ J c (m₀ x, w) ∧
      ∀ j, j ≠ t → J (m₀ x, w) ≠ o₀ (m₀ x) ≫ mk₀ j)
    (hU : U ∈ ball (0 : ℂ) R) (hB : B ∈ ball (0 : ℂ) R)
    (hu : J (m₀ x, U) = o₀ (m₀ x) ≫ mk₀ t) (hb : J (m₀ x, B) = (p₀) x)
    (v : Model d₄) (hw : w ∈ ball (0 : ℂ) R) (ha : w ≠ U) (hd : w ≠ B) :
    AnalyticAt ℂ ((Q₀) v) w := by
  obtain ⟨l,u,hs,he⟩ := spin_image_cover hr hx S (hc w hw).1
  refine spin_form_regular hr hx S l hs (fun y hy => (hc y hy).1) hw he ?_ v
  intro j hj
  have he' : u = 0 := (S.patch l).isolated _ (ball_subset_closedBall
    (ball_subset_ball (S.disk l).small_lt.le hs)) j hj
  subst u
  have hm := he.symm.trans (spin_image_mark hr hx S l j hj)
  have hi {a : ℂ} (ha : a ∈ ball (0 : ℂ) R) (he : J (m₀ x, w) = J (m₀ x, a)) : w = a := by
    exact congrArg Prod.snd ((hc w hw).1.2.1.self_of_nhds.symm.trans
      ((congrArg c he).trans (hc a ha).1.2.1.self_of_nhds))
  cases j using Fin.cases with
  | zero => exact hd (hi hB ((hm.trans (total_zero hr hx)).trans hb.symm))
  | succ j =>
    have h := hm.trans (total_succ hr hx j)
    by_cases hjt : j = t
    · subst j
      exact ha (hi hU (h.trans hu.symm))
    exact (hc w hw).2 j hjt h

end Drop.Genus
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
