import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicFadeVerticalRemainder

/-! A disk system has a unique centre at the moving marking, with weight one. -/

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
namespace Drop.Genus

attribute [local instance] finiteType
open scoped Real ComplexConjugate
open WP.Geometry.Prestable Physical.Boundary Surface Surface.Sphere Forget.Fibre
open Physical.Liouville Moving.FibreIntegral Metric Surface.Variation

local notation "h₄" => stable_succ hr
local notation "h₅" => stable_succ h₄
local notation "N₄" => (markedMetric h₄)
local notation "U₄" => uniformizes h₄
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

omit [Smooth ((domains (stable_succ hr)).curve i x).prestable.projection] in
theorem spin_main_exists : ∃! l, (S.disk l).point 0 = (Y).prestable.marks 0 := by
  obtain ⟨l,w,hw,he⟩ := Surface.Variation.cover S (Surface.marked h₄ (C := Y) 0)
  have hw' := ball_subset_ball (S.disk l).small_lt.le hw
  have h : (S.disk l).point w = (Y).prestable.marks 0 :=
    (param_point h₄ _ hw').symm.trans (congrArg Surface.point he)
  have h₀ := (S.patch l).isolated w (ball_subset_closedBall hw') 0 h
  subst w
  exact ⟨l,h,fun m hm => S.distinct (hm.trans h.symm)⟩

omit [Smooth ((domains (stable_succ hr)).curve i x).prestable.projection] in
def spinMain : Fin S.size := (spin_main_exists hr S).exists.choose

omit [Smooth ((domains (stable_succ hr)).curve i x).prestable.projection] in
theorem spin_main_at : (S.disk (spinMain hr S)).point 0 = (Y).prestable.marks 0 :=
  (spin_main_exists hr S).exists.choose_spec

theorem spin_residue_unique (l : Fin S.size)
    (hk : (S.disk k).point 0 = (Y).prestable.marks 0)
    (hl : (S.disk l).point 0 = (Y).prestable.marks 0) (u v : Model d₄) :
    spinChartResidue hr hx S k u v = spinChartResidue hr hx S l u v := by
  rw [S.distinct (hk.trans hl.symm)]

theorem spin_residue_sum_of_mark (hk : (S.disk k).point 0 = (Y).prestable.marks 0)
    (u v : Model d₄) :
    ∑ l, S.weight l l 0 * (spinChartResidue hr hx S l u v).im =
      (spinChartResidue hr hx S k u v).im := by
  rw [Finset.sum_eq_single k]
  · rw [show S.weight k k 0 = 1 from (S.weight_one k hk).self_of_nhds,one_mul]
  · intro l _ hl
    have h : (S.disk l).point 0 ≠ (Y).prestable.marks 0 :=
      fun h' => hl (S.distinct (h'.trans hk.symm))
    rw [spin_residue_off hr hx S l h,Complex.zero_im,mul_zero]
  simp

theorem spin_residue_sum (u v : Model d₄) :
    ∑ l, S.weight l l 0 * (spinChartResidue hr hx S l u v).im =
      (spinChartResidue hr hx S (spinMain hr S) u v).im :=
  spin_residue_sum_of_mark hr hx S _ (spin_main_at hr S) u v

end Drop.Genus
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
