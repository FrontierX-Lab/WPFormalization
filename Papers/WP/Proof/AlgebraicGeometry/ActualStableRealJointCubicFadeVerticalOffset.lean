import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicFadeVerticalMass
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicFadeVerticalMarks

/-! The primitive with a holomorphic correction at a retained marking is locally in L². -/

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

open WP.Geometry.Prestable Physical.Boundary Surface Surface.Sphere Forget.Fibre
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
    (S : Forget.Fibre.System (forget hr) ((domains
      hr).curve i x))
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

open Relative
local notation "Λ" f:max v:max => Liouville.lift Z₄ (basePair J₄ v) (asComplex f)

theorem fibre_offset_bound (t : Fin n) (ht : (S.disk k).point 0 = (Y).prestable.marks t)
    (u : Model d₄) {b : ℂ → ℂ} (hb : AnalyticAt ℂ b 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ z in 𝓝[≠] (0 : ℂ),
      ‖(b z - b 0) * fibre_quadratic hx S k u z‖ ≤ C := by
  obtain ⟨C,hC,h⟩ := fibre_quadratic_bound hx S k t ht u
  let M := ‖deriv b 0‖ + 1
  have hm : 0 < M := by unfold M; positivity
  have hd := hb.differentiableAt.hasDerivAt.tendsto_slope.norm
  have he : ‖deriv b 0‖ < M := lt_add_one _
  refine ⟨M * C, mul_pos hm hC, ?_⟩
  filter_upwards [hd.eventually (gt_mem_nhds he),h,self_mem_nhdsWithin] with z hz hz' hn
  have hl : ‖(b z - b 0) / z‖ ≤ M := by
    simpa only [slope_def_field,sub_zero] using (le_of_lt hz)
  calc
    _ = ‖(b z - b 0) / z‖ * (‖z‖ * ‖fibre_quadratic hx S k u z‖) := by
      rw [← mul_assoc,← norm_mul,div_mul_cancel₀ _ (show z ≠ 0 from hn),norm_mul]
    _ ≤ _ := mul_le_mul hl (by rwa [fibre_quadratic_norm]) (by positivity) hm.le

theorem fibre_offset_mass (t : Fin n) (ht : (S.disk k).point 0 = (Y).prestable.marks t)
    (σ : Model d₄ → ℂ) (ha : AnalyticAt ℂ σ x) (hz : σ x = 0)
    (he : ∀ᶠ a in 𝓝 x, (H) (a, σ a) = (coords).point a ≫ (oldMark) t)
    (ho : ∀ᶠ p in 𝓝 (x, (0 : ℂ)), p.2 ≠ σ p.1 → offSection hx S k p)
    (v u : Model d₄) {b : ℂ → ℂ} (hb : AnalyticAt ℂ b 0) (hb₀ : b 0 = fderiv ℂ σ x v) :
    ∃ r > 0, IntegrableOn (fun z =>
      ‖((Λ φ₄ v) (x, z) - b z) * fibre_quadratic hx S k u z‖ ^ 2)
      (ball (0 : ℂ) r) := by
  obtain ⟨r,hr',hm⟩ := fibre_lift_mass hx S k t ht σ ha hz he ho v u
  obtain ⟨C,hC,hb'⟩ := fibre_offset_bound hx S k t ht u hb
  have hc : IntegrableOn (fun _ => 2 * C ^ 2) (ball (0 : ℂ) r) :=
    (continuous_const.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set
      ball_subset_closedBall
  refine dominated_mass ⟨r,hr',(hm.const_mul 2).add hc⟩ ?_
  filter_upwards [ball_mem_nhds (0 : ℂ) (S.disk k).small.pos,
    eventually_nhdsWithin_iff.mp hb',hb.eventually_analyticAt] with z hz' hB hB' hn
  constructor
  · have hd := ball_subset_closedBall (ball_subset_ball (S.disk k).small_lt.le hz')
    have ho' : ∀ᶠ p in 𝓝 (x, z), offSection hx S k p :=
      eventually_all.mpr fun j => S.avoids_mark R₄ hx D₄ (atlas h₄) (atlas h₅) k hd j
        (fun h => hn ((S.patch k).isolated _ hd j h))
    have hs := (leaf_regular_near N₄ U₄ hx S k
      (fun _ _ _ => rfl) hz').self_of_nhds ho'
    have hl' := (lift_smooth hs.2.smooth Z₄ (basePair J₄ v)).continuousAt
    have hl₀ : ContinuousAt (fun z => (Λ φ₄ v) (x, z)) z :=
      hl'.comp (continuousAt_const.prodMk continuousAt_id)
    exact (((hl₀.sub hB'.continuousAt).mul
      (fibre_quadratic_analytic hx S k u hz' hn).continuousAt).norm.pow 2)
  let p := ((Λ φ₄ v) (x, z) - b 0) * fibre_quadratic hx S k u z
  let q := (b z - b 0) * fibre_quadratic hx S k u z
  have hq : ‖q‖ ≤ C := hB hn
  have hm' : ((Λ φ₄ v) (x, z) - b z) * fibre_quadratic hx S k u z = p - q := by
    unfold p q
    ring
  rw [Real.norm_of_nonneg (sq_nonneg _),hm']
  change ‖p - q‖ ^ 2 ≤ 2 * ‖((Λ φ₄ v) (x, z) - fderiv ℂ σ x v) *
    fibre_quadratic hx S k u z‖ ^ 2 + 2 * C ^ 2
  rw [← hb₀]
  refine (pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans
    (add_le_add_right hq _)) 2).trans ?_
  change (‖p‖ + C) ^ 2 ≤ 2 * ‖p‖ ^ 2 + 2 * C ^ 2
  nlinarith [sq_nonneg (‖p‖ - C)]

end Drop.Genus
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
