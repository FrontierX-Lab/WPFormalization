import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicFadeVerticalRetained
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicSpinNativeResidue

/-! The speed of the moving marking in a genuine fibre disk and its primitive residue. -/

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
local notation "C₄" => FramedChart.coordinates (domains h₄ i)
local notation "B₄" => StableMarkedFamilyOver.family (Pieces.family (domains h₄) i)
local notation "M₄" => PointedPrestableFamily.marks (StableMarkedCurveFamily.prestable B₄)
local notation "K₄" => Patch.recover (j := i) (x := x) (D) R₄ h₀ D₄ (atlas h₄) (atlas h₅)

def spinSection (a : Model d₄) : ℂ := ((K₄) ((C₄).point a ≫ M₄ 0)).2

def spinSpeed (u : Model d₄) : ℂ :=
  fderiv ℂ (spinSection hr hx S k) x u - fibreMotion hr hx H u 0

open scoped Classical in
def spinChartResidue (u v : Model d₄) : ℂ :=
  if (S.disk k).point 0 = (Y).prestable.marks 0 then
    spinSpeed hr hx S k u * fibre_residue h₀ S k v
  else 0

theorem spin_section_germ {σ : Model d₄ → ℂ} (ha : AnalyticAt ℂ σ x) (hz : σ x = 0)
    (he : ∀ᶠ a in 𝓝 x, H (a, σ a) = (C₄).point a ≫ M₄ 0) :
    spinSection hr hx S k =ᶠ[𝓝 x] σ := by
  have hzc : (0 : ℂ) ∈ ball (0 : ℂ) (S.disk k).small.r := mem_ball_self (S.disk k).small.pos
  have h := (genuine h₀ S k hzc).self_of_nhds.2.1
  have ht : Tendsto (fun a => (a, σ a)) (𝓝 x) (𝓝 (x, (0 : ℂ))) :=
    tendsto_id.prodMk_nhds (hz ▸ ha.continuousAt.tendsto)
  filter_upwards [he,ht.eventually h] with a ha₁ ha₂
  rw [spinSection,← ha₁]
  exact congrArg Prod.snd ha₂

theorem spin_residue_eq (ht : (S.disk k).point 0 = (Y).prestable.marks 0)
    (u v : Model d₄) {σ : Model d₄ → ℂ} (ha : AnalyticAt ℂ σ x) (hz : σ x = 0)
    (he : ∀ᶠ a in 𝓝 x, H (a, σ a) = (C₄).point a ≫ M₄ 0) :
    spinChartResidue hr hx S k u v =
      (fderiv ℂ σ x u - fibreMotion hr hx H u 0) * fibre_residue h₀ S k v := by
  rw [spinChartResidue,ite_eq_left ht,spinSpeed,(spin_section_germ hr hx S k ha hz he).fderiv_eq]

theorem spin_residue_off (ht : (S.disk k).point 0 ≠ (Y).prestable.marks 0)
    (u v : Model d₄) : spinChartResidue hr hx S k u v = 0 := by
  rw [spinChartResidue,ite_eq_right ht]

theorem spin_continuous_at {u : Model d₄} (hu : fderiv ℂ ((forget hr).onChart i) x u = 0)
    (v : Model d₄) (hz : z ∈ ball (0 : ℂ) (S.disk k).small.r)
    (ho : ∀ t, (S.disk k).point z ≠ (Y).prestable.marks t) :
    ContinuousAt (spinPrimitive hr hx S k u v) z := by
  have hd := ball_subset_closedBall (ball_subset_ball (S.disk k).small_lt.le hz)
  have he : ∀ᶠ p in 𝓝 (x, z), offSection h₀ S k p :=
    eventually_all.mpr fun t => S.avoids_mark R₄ h₀ D₄ (atlas h₄) (atlas h₅) k hd t (ho t)
  have h := ((leaf_regular_near N₄ U₄ h₀ S k
    (fun _ _ _ => rfl) hz).self_of_nhds he).2
  have hp : ContinuousAt (fun w => (x, w)) z := continuousAt_const.prodMk continuousAt_id
  have hl := (lift_smooth h.smooth Z₄ (basePair J₄ u)).continuousAt.comp hp
  have ht := (dz_smooth (lift_smooth h.smooth Z₄ (basePair J₄ v)) (Liouville.mirror Z₄))
    |>.continuousAt.comp hp
  have ha := (exp_smooth h.smooth).continuousAt.comp hp
  exact (hl.sub (spin_motion_analytic hr hx S k hu hz).continuousAt).mul
    ((ha.mul ht).star)

theorem spin_unmarked_mass {u : Model d₄} (hu : fderiv ℂ ((forget hr).onChart i) x u = 0)
    (v : Model d₄) (ho : ∀ t, (S.disk k).point 0 ≠ (Y).prestable.marks t) :
    ∃ r > 0, IntegrableOn (fun z => ‖spinPrimitive hr hx S k u v z‖ ^ 2)
      (ball (0 : ℂ) r) := by
  have hp := half_pos (S.disk k).small.pos
  refine ⟨_,hp,IntegrableOn.mono_set (ContinuousOn.integrableOn_compact
    (isCompact_closedBall _ _) ?_) ball_subset_closedBall⟩
  intro w hw
  have hz := closedBall_subset_ball (half_lt_self (S.disk k).small.pos) hw
  have hd := ball_subset_closedBall (ball_subset_ball (S.disk k).small_lt.le hz)
  have he : ∀ t, (S.disk k).point w ≠ (Y).prestable.marks t := by
    intro t ht
    have hm := (S.patch k).isolated w hd t ht
    exact ho t (hm ▸ ht)
  exact ((spin_continuous_at hr hx S k hu v hz he).norm.pow 2).continuousWithinAt

end Drop.Genus
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
