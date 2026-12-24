import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicFadeVerticalResidue

/-! A common L² remainder after the primitive residue is removed in each fibre disk. -/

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
local notation "h₀" => spin_domain hr hx
local notation "D" => System.patch S k
local notation "H" => Patch.familyPoint (j := i) (x := x) (D) R₄ h₀ D₄ (atlas h₄) (atlas h₅)
local notation "J₄" => Hermitian.J d₄
local notation "Z₄" => (ver (Model d₄) 1, ver (Model d₄) Complex.I)
local notation "φ₄" => leafLog N₄ h₀ S k

open Physical.Liouville.Puncture

theorem spin_moving_mass {u : Model d₄} (hu : fderiv ℂ ((forget hr).onChart i) x u = 0)
    (v : Model d₄) (ht : (S.disk k).point 0 = (Y).prestable.marks 0) :
    ∃ r > 0, IntegrableOn (fun z =>
      ‖spinPrimitive hr hx S k u v z - spinChartResidue hr hx S k u v / z‖ ^ 2)
      (ball (0 : ℂ) r) := by
  obtain ⟨σ,ha,hz,he,ho⟩ := leaf_section h₀ S k 0 ht
  let d := fderiv ℂ σ x u - fibreMotion hr hx H u 0
  let b := fun z => fibreMotion hr hx H u z + d
  have hzc : (0 : ℂ) ∈ ball (0 : ℂ) (S.disk k).small.r := mem_ball_self (S.disk k).small.pos
  have hb : AnalyticAt ℂ b 0 := (spin_motion_analytic hr hx S k hu hzc).add analyticAt_const
  have hb₀ : b 0 = fderiv ℂ σ x u := by unfold b d; ring
  obtain ⟨r,hr',hm⟩ := fibre_offset_mass h₀ S k 0 ht σ ha hz he ho u v hb hb₀
  let g := fun z => d * fibre_regular_part h₀ S k v z
  have hg : ContinuousAt g 0 :=
    continuousAt_const.mul (fibre_regular_part_analytic h₀ S k 0 ht v 0 hzc).continuousAt
  let C := ‖g 0‖ + 1
  have hC : ‖g 0‖ < C := lt_add_one _
  have hc : IntegrableOn (fun _ => 2 * C ^ 2) (ball (0 : ℂ) r) :=
    (continuous_const.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set
      ball_subset_closedBall
  refine dominated_mass ⟨r,hr',(hm.const_mul 2).add hc⟩ ?_
  filter_upwards [ball_mem_nhds (0 : ℂ) (S.disk k).small.pos,
    hg.norm.eventually (gt_mem_nhds hC)] with z hz' hB hn
  constructor
  · have hd := ball_subset_closedBall (ball_subset_ball (S.disk k).small_lt.le hz')
    have ho' := fun t (h : (S.disk k).point z = (Y).prestable.marks t) =>
      hn ((S.patch k).isolated _ hd t h)
    have hs := spin_continuous_at hr hx S k hu v hz' ho'
    exact ((hs.sub (continuousAt_const.div continuousAt_id hn)).norm.pow 2)
  let p := (Liouville.lift Z₄ (basePair J₄ u) (asComplex φ₄) (x, z) - b z) *
    fibre_quadratic h₀ S k v z
  have hp : spinPrimitive hr hx S k u v z - spinChartResidue hr hx S k u v / z =
      p + g z := by
    unfold spinPrimitive p b g
    rw [spin_residue_eq hr hx S k ht u v ha hz he,fibre_quadratic_split h₀ S k v hn]
    unfold d
    ring
  rw [Real.norm_of_nonneg (sq_nonneg _), hp]
  refine (pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le _ _).trans
    (add_le_add_right (le_of_lt hB) _)) 2).trans ?_
  change (‖p‖ + C) ^ 2 ≤ 2 * ‖p‖ ^ 2 + 2 * C ^ 2
  nlinarith [sq_nonneg (‖p‖ - C)]

theorem spin_chart_mass {u : Model d₄} (hu : fderiv ℂ ((forget hr).onChart i) x u = 0)
    (v : Model d₄) :
    ∃ r > 0, IntegrableOn (fun z =>
      ‖spinPrimitive hr hx S k u v z - spinChartResidue hr hx S k u v / z‖ ^ 2)
      (ball (0 : ℂ) r) := by
  by_cases ht : (S.disk k).point 0 = (Y).prestable.marks 0
  · exact spin_moving_mass hr hx S k hu v ht
  simp only [spin_residue_off hr hx S k ht u v,zero_div,sub_zero]
  by_cases he : ∃ t, (S.disk k).point 0 = (Y).prestable.marks t
  · obtain ⟨t,h⟩ := he
    revert h
    refine Fin.cases ?_ ?_ t
    · exact fun h₁ => (ht h₁).elim
    exact fun t' h₁ => spin_retained_mass hr hx S k hu v t' h₁
  exact spin_unmarked_mass hr hx S k hu v (fun t h => he ⟨t,h⟩)

end Drop.Genus
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
