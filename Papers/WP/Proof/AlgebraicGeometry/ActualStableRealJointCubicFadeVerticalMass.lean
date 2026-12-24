import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicFadeVerticalHorizontal
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPLeafFamily

/-! Square integrability at a marked point after subtracting the section velocity. -/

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


theorem fibre_tangent_bound (t : Fin n) (ht : (S.disk k).point 0 = (Y).prestable.marks t)
    (u : Model d₄) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ z in 𝓝[≠] (0 : ℂ), ‖tangent J₄ φ₄ u (x, z)‖ ≤ C := by
  obtain ⟨C,hC,h⟩ := fibre_quadratic_bound hx S k t ht u
  refine ⟨4 * C, by positivity, ?_⟩
  filter_upwards [h,fibre_leaf_scale hx S k t ht,
    cusp_log_factor.filter_mono nhdsWithin_le_nhds] with z hz he hl
  calc
    _ ≤ ‖tangent J₄ φ₄ u (x, z)‖ * (4 * Real.exp (φ₄ (x, z)) *
        (‖z‖ * Real.log ‖z‖) ^ 2) := le_mul_of_one_le_right (norm_nonneg _) he
    _ = 4 * (‖z‖ * (Real.exp (φ₄ (x, z)) * ‖tangent J₄ φ₄ u (x, z)‖)) *
        (‖z‖ * Real.log ‖z‖ ^ 2) := by ring
    _ ≤ 4 * C * 1 := by gcongr
    _ = _ := mul_one _

open Relative
local notation "Λ" f:max v:max => Liouville.lift Z₄ (basePair J₄ v) (asComplex f)

theorem fibre_lift_mass (t : Fin n) (ht : (S.disk k).point 0 = (Y).prestable.marks t)
    (σ : Model d₄ → ℂ) (ha : AnalyticAt ℂ σ x) (hz : σ x = 0)
    (he : ∀ᶠ a in 𝓝 x, (H) (a, σ a) = (coords).point a ≫ (oldMark) t)
    (ho : ∀ᶠ p in 𝓝 (x, (0 : ℂ)), p.2 ≠ σ p.1 → offSection hx S k p)
    (v u : Model d₄) :
    ∃ r > 0, IntegrableOn (fun z =>
      ‖((Λ φ₄ v) (x, z) - fderiv ℂ σ x v) * fibre_quadratic hx S k u z‖ ^ 2)
      (ball (0 : ℂ) r) := by
  let f := centredLog N₄ hx S k σ
  have hh := centred_cusp N₄ U₄ hx S k σ ha hz ho (fun _ _ _ => rfl) t he
  have hq : ∀ᶠ p in 𝓝 (x, (0 : ℂ)), p.2 ≠ 0 →
      ContDiffAt ℝ ∞ f p ∧ Equation Z₄ (asComplex f) p := by
    have hc := centred_metric N₄ U₄ hx S k σ ha hz ho (fun _ _ _ => rfl)
    filter_upwards [hc.eventually_nhds] with p hp hn
    have hu : ∀ᶠ q in 𝓝 p, q.2 ≠ 0 :=
      (continuous_snd.tendsto p).eventually (eventually_ne_nhds hn)
    have hs := hu.mp hp
    have ht' := hs.mono fun _ h => h.1
    refine ⟨ht'.self_of_nhds, ht'.mono fun _ h => asComplex_smooth h, Eventually.of_forall
      (fun _ => Complex.conj_ofReal _), ?_⟩
    filter_upwards [ht'.eventually_nhds,hs] with a ha' ha''
    exact frozen_identity ha' ha''.2.choose_spec
  obtain ⟨r,hr',hu,hc⟩ := cusp_radii hh hq
  obtain ⟨r',hr'',hm⟩ := mixed_mass J₄ hr' hu hc v
  obtain ⟨C,hC,hb⟩ := fibre_tangent_bound hx S k t ht u
  refine dominated_mass ⟨r',hr'',hm.mul_const (C ^ 2)⟩ ?_
  have hp : Tendsto (fun a => (x, a)) (𝓝 (0 : ℂ)) (𝓝 (x, (0 : ℂ))) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  filter_upwards [hp.eventually hq,closedBall_mem_nhds (0 : ℂ) hr',
    ball_mem_nhds (0 : ℂ) (S.disk k).small.pos,eventually_nhdsWithin_iff.mp hb]
    with z hq' hrz hh' hb' hn
  have hzc : (x, z).2 ≠ 0 := hn
  have hd := ball_subset_closedBall (ball_subset_ball (S.disk k).small_lt.le hh')
  have ho' : ∀ᶠ p in 𝓝 (x, z), offSection hx S k p :=
    eventually_all.mpr fun j => S.avoids_mark R₄ hx D₄ (atlas h₄) (atlas h₅) k hd j
      (fun h => hn ((S.patch k).isolated _ hd j h))
  have hs := ho'.eventually_nhds.mp (leaf_regular_near N₄ U₄ hx S k
    (fun _ _ _ => rfl) hh')
  have hφ := hs.self_of_nhds.2
  have hf := (hq' hzc).2
  have he' : f =ᶠ[𝓝 (x, z)] fun p => φ₄ (p.1, σ p.1 + p.2) := by
    filter_upwards [continuousAt_snd.eventually (eventually_ne_nhds hn)] with p hp'
    exact ite_eq_right hp'
  have hl := shift_lift v ha hz (hu _ (mem_closedBall_self hr'.le) z hrz hn)
    (hs.mono fun _ h => h.1) hf hφ he'
  constructor
  · have hl' := (lift_smooth hφ.smooth Z₄ (basePair J₄ v)).continuousAt
    have hl₀ : ContinuousAt (fun z => (Λ φ₄ v) (x, z)) z :=
      hl'.comp (continuousAt_const.prodMk continuousAt_id)
    exact (((hl₀.sub continuousAt_const).mul
      (fibre_quadratic_analytic hx S k u hh' hn).continuousAt).norm.pow 2)
  have hnorm : ‖Liouville.area (asComplex f) (x, z)‖ = Real.exp (φ₄ (x, z)) := by
    simp [Liouville.area,asComplex,f,centredLog,hn,hz]
  have hm' : ‖(Λ f v) (x, z)‖ * Real.exp (φ₄ (x, z)) =
      ‖Liouville.mixed Z₄ (basePair J₄ v) (asComplex f) (x, z)‖ := by
    rw [← hnorm,← norm_mul,show _ * Liouville.area _ _ = _ from
      congrFun (Liouville.lift_eq Z₄ (basePair J₄ v) (asComplex f)) (x, z),Pi.neg_apply,norm_neg,
      ← mixed_cc hf.1 hf.2.1 (basePair J₄ v) Z₄,RCLike.norm_conj]
  rw [Real.norm_of_nonneg (sq_nonneg _),hl,norm_mul,fibre_quadratic_norm,← mul_assoc,hm',
    mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hb' hn) 2) (sq_nonneg _)

end Drop.Genus
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
