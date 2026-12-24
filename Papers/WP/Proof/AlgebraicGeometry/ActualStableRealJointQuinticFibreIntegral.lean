import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointQuinticFibreHyperbolic

/-! Uniform truncation on an entire smooth unmarked fibre and its hyperbolic cubic integral. -/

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
local notation "hr₁" => stable_succ hr
local notation "V" => RealModel (WP.dimension g n)
local notation "Idx" => Index (families hr)
local notation "d₀" => WP.dimension g n
local notation "c₀" => complexify d₀
local notation "R₀" => comparisons hr
local notation "D₀" => dimension_succ hr

open scoped Real

open WP.Geometry.Prestable Physical.Boundary Surface Forget.Fibre
open Physical.Liouville Moving.FibreIntegral Metric
variable {hr}
local notation "h₄" => hr
local notation "h₅" => stable_succ h₄
local notation "N₄" => (markedMetric h₄)
local notation "U₄" => uniformizes h₄
local notation "d₄" => WP.dimension g n
local notation "d₅" => WP.dimension g (n + 1)
local notation "Q₅" => domains h₅
local notation "B" => Model d₄ × ℂ
local notation "R₄" => comparisons h₄
local notation "D₄" => dimension_succ h₄
variable {i : Index (families hr)}
    {x y : Model (WP.dimension g n)}
local notation "Y" => Pieces.curve (domains h₄) i x
local notation "Y'" => Pieces.curve (domains h₄) i y
local notation "coords" => FramedChart.coordinates (domains h₄ i)
local notation "base" => StableMarkedFamilyOver.family (Pieces.family (domains h₄) i)
local notation "pr" => PointedPrestableFamily.projection (StableMarkedCurveFamily.prestable base)
local notation "oldMark" => PointedPrestableFamily.marks (StableMarkedCurveFamily.prestable base)
variable (hx : x ∈ (domains hr i).coordinates.domain)
    [Smooth ((domains hr).curve i x).prestable.projection]
    (S : Forget.Fibre.System (forget hr) ((domains hr).curve i x))
    (k : Fin S.size) {z : ℂ}
local notation "D" => System.patch S k
local notation "L" => Patch.sheet (j := i) (x := x) (D) R₄ hx D₄ (atlas h₄) (atlas h₅)
local notation "H" => Patch.familyPoint (j := i) (x := x) (D) R₄ hx D₄ (atlas h₄) (atlas h₅)
local notation "G" p:max => Pieces.curve (domains h₅) (Patch.i (D)) ((L) p)

section
local notation "K" => prodJ (Hermitian.J d₄)

local notation "J₄" => Hermitian.J d₄
local notation "A₄" => ver (Model d₄) 1
local notation "B₄" => ver (Model d₄) Complex.I
local notation "Z₄" => (A₄, B₄)
local notation "φ₄" => leafLog N₄ hx S k
local notation "w₄" => leafWeight N₄ hx S k


open Puncture

local notation "c₅" => complexify d₅
local notation "H₆" => canonicalHeight h₅
local notation "S₅" => comparisons h₅
local notation "M₆" => Pieces.Cutoffs.metric (cutoffs h₅) S₅ 0

private theorem agrees_below (l : Index (families h₅)) {y : Model d₅}
    (hy : y ∈ valid h₅ l) {j : ℕ} (hj : (H₆).value l ((c₅).symm y) + 1 < j) :
    (approximation N₄ j).normSq l =ᶠ[𝓝 y] (N₄).normSq l := by
  have ht : (H₆).value l ((c₅).symm y) < j - 1 := lt_sub_iff_add_lt.mpr hj
  have hu := (((H₆).smooth l).contDiffAt ((smooth_open h₅ l).mem_nhds hy)).comp y
    (c₅).symm.contDiff.contDiffAt
  filter_upwards [(valid_open h₅ l).mem_nhds hy, hu.continuousAt.eventually
    (gt_mem_nhds ht)] with w hw hc
  have he : 1 ≤ j - (H₆).value l ((c₅).symm w) := by
    change (H₆).value l ((c₅).symm w) < j - 1 at hc
    linarith
  change (M₆).normSq l w * Real.exp (logTruncation H₆ M₆ N₄ j l w) = (N₄).normSq l w
  have hm := (M₆).positive l w (valid_sub h₅ l hw)
  rw [logTruncation,indicator_of_mem hw,Real.smoothTransition.one_of_one_le he,one_mul,
    Real.exp_sub,Real.exp_log ((N₄).positive l w hw),Real.exp_log hm]
  field_simp

variable (hn : n = 0)
include hn

omit [Smooth ((domains hr).curve i x).prestable.projection] in
private theorem non_mark (z : ℂ) : ∀ t, (S.disk k).point z ≠ (Y).prestable.marks t := by
  intro t
  exact False.elim (by have ht := t.isLt; omega)

private theorem full_disk :
    ∀ᶠ j in atTop, ∀ z ∈ tsupport (S.weight k k),
      (approximation N₄ j).normSq (D).i =ᶠ[𝓝 ((L) (x,z))] (N₄).normSq (D).i := by
  let h (z : ℂ) := (H₆).value (D).i ((c₅).symm ((L) (x,z)))
  have hc : ContinuousOn h (tsupport (S.weight k k)) := by
    intro z hz
    obtain ⟨hl,hv,_⟩ :=
      fibre_sheet hx S k (S.weight_inner k hz) (non_mark S k hn z)
    have hu := (((H₆).smooth (D).i).contDiffAt ((smooth_open h₅ _).mem_nhds hv)).comp
      ((L) (x,z)) (c₅).symm.contDiff.contDiffAt
    have hp : ContinuousAt (fun z : ℂ => (x,z)) z := continuousAt_const.prodMk continuousAt_id
    exact ((hu.continuousAt.comp hl.continuousAt).comp hp).continuousWithinAt
  obtain ⟨C,hC⟩ := (show IsCompact (tsupport (S.weight k k)) from
    S.weight_compact k).exists_bound_of_continuousOn hc
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_gt_atTop (C + 1))] with j hj z hz
  have hv := (fibre_sheet hx S k (S.weight_inner k hz) (non_mark S k hn z)).2.1
  apply agrees_below (hr := hr) (D).i hv
  exact lt_of_le_of_lt (add_le_add_left ((le_abs_self (h z)).trans (hC z hz)) 1) hj

omit hn in
def diskDensity (u v w t : Model d₄) (z : ℂ) :=
  S.weight k k z * (Real.exp (φ₄ (x,z)) *
    pfFour (fun a b => residual J₄ φ₄ a b (x,z)) u v w t)

omit hn in
def diskCube (μ : SourceMetric hr) (u v w t : Model d₄) (z : ℂ) :=
  S.weight k k z * sheetCube hx S k z μ ![hor u,hor v,hor w,hor t,A₄,B₄]

theorem integrable_disk_density (u v w t : Model d₄) :
    Integrable (diskDensity hx S k u v w t) := by
  unfold diskDensity
  apply Continuous.integrable_of_hasCompactSupport _ (S.weight_compact k).mul_right
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hz : z ∈ tsupport (S.weight k k)
  · have hs (a b) := (fibre_smooth_residual hx S k
      (S.weight_inner k hz) (non_mark S k hn z) a b).self_of_nhds
    have hc (a b : Model d₄) :
        ContinuousAt (fun y : ℂ => residual J₄ φ₄ a b (x,y)) z := (hs a b).1.continuousAt
    exact (S.weight_smooth k k).continuous.continuousAt.mul
      ((hs u v).2.continuousAt.rexp.mul
        ((((hc u v).mul (hc w t)).sub ((hc u w).mul (hc v t))).add ((hc u t).mul (hc v w))))
  exact (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq
    ((notMem_tsupport_iff_eventuallyEq.mp hz).mono fun y hy => by
      change S.weight k k y = 0 at hy
      rw [Pi.mul_apply,hy,zero_mul])

set_option maxHeartbeats 1300000 in
-- Compact fibre supports allow one truncation for all the finite summands simultaneously.
theorem hyperbolic_fibre :
    ∀ᶠ j in atTop, ∀ u v w t : Model d₄,
      (∀ k, Integrable (diskCube hx S k (approximation N₄ j) u v w t)) ∧
      π ^ 3 * (∑ k, ∫ z : ℂ, diskCube hx S k (approximation N₄ j) u v w t z) =
        6 * (∑ k, ∫ z : ℂ, diskDensity hx S k u v w t z) := by
  filter_upwards [eventually_all.mpr fun k => full_disk hx S k hn] with j hj u v w t
  let μ := approximation N₄ j
  have he (k : Fin S.size) (z : ℂ) :
      π ^ 3 * diskCube hx S k μ u v w t z = 6 * diskDensity hx S k u v w t z := by
    unfold diskCube diskDensity
    by_cases hw : S.weight k k z = 0
    · simp [hw]
    have hz := subset_tsupport _ hw
    have hc := cube_of_germ hx S k (S.weight_inner k hz) (non_mark S k hn z) μ
      (hj k z hz) u v w t
    rw [mul_left_comm, hc,mul_left_comm _ (6 : ℝ)]
  constructor
  · intro k
    refine (((integrable_disk_density hx S k hn u v w t).const_mul 6).const_mul
      ((π ^ 3)⁻¹)).congr (Eventually.of_forall fun z => ?_)
    dsimp only
    rw [← he k z,inv_mul_cancel_left₀ (by positivity)]
  rw [Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← integral_const_mul,← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall (he k))

end
end Drop.Genus
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
