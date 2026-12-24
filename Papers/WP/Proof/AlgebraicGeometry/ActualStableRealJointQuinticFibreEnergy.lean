import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointQuinticFibreGreen

/-! The cube integral as a signed energy of vertical derivatives on the full smooth fibre. -/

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

open Plane

local notation "F₄" a:max b:max => Relative.restrict x (residual J₄ φ₄ a b)
local notation "wt₅" => S.weight k k

private theorem local_green_test {f w : ℂ → ℝ} (hw : FibreIntegral.Test w)
    (hf : ∀ z ∈ tsupport w, ∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ f y) :
    IntegrableOn f (tsupport w) ∧ Integrable (fun z => w z * dd f z) ∧
      (∫ z, w z * dd f z) = ∫ z, f z * dd w z := by
  obtain ⟨g,hg,hk,he⟩ := Relative.local_extension hw.compact f hf
  have hh : (fun z => w z * dd f z) = fun z => w z * dd g z := by
    funext z
    by_cases hz : z ∈ tsupport w
    · rw [show dd g z = dd f z from Relative.congr _ (he z hz) _ _]
    rw [(notMem_tsupport_iff_eventuallyEq.mp hz).self_of_nhds,Pi.zero_apply,zero_mul,zero_mul]
  rw [hh,green_sym hw (show FibreIntegral.Test g from ⟨hg,hk⟩)]
  refine ⟨?_,?_,?_⟩
  · have hc : ContinuousOn f (tsupport w) :=
      fun z hz => (hf z hz).self_of_nhds.continuousAt.continuousWithinAt
    exact hc.integrableOn_compact hw.compact
  · have hc : Continuous (dd g) := continuous_iff_continuousAt.mpr
      fun _ => (dd_cont hg.contDiffAt).continuousAt
    exact Continuous.integrable_of_hasCompactSupport (hw.smooth.continuous.mul hc)
      (hw.compact.mul_right (f' := dd g))
  apply integral_congr_ae
  filter_upwards with z
  by_cases hz : z ∈ tsupport w
  · rw [(he z hz).self_of_nhds]
  rw [dd_outside hz,mul_zero,mul_zero]

variable (hn : n = 0)
include hn

private theorem local_pair (u v w t : Model d₄) :
    IntegrableOn ((F₄ u v) * (F₄ w t)) (tsupport (wt₅)) ∧
      Integrable (greenTerm hx S k u v w t) ∧
      (∫ z, greenTerm hx S k u v w t z) =
        ∫ z, ((F₄ u v) * (F₄ w t)) z * dd (wt₅) z := by
  refine local_green_test ⟨S.weight_smooth k k,S.weight_compact k⟩ ?_
  intro z hz
  have ho : ∀ a, (S.disk k).point z ≠ (Y).prestable.marks a :=
    fun a => False.elim (by have h := a.isLt; omega)
  have he (a b) := fibre_smooth_residual hx S k (S.weight_inner k hz) ho a b
  filter_upwards [he u v,he w t] with y hy hy'
  exact hy.1.mul hy'.1

theorem green_sum (u v w t : Model d₄) :
    (∑ k, ∫ z, greenTerm hx S k u v w t z) = 0 := by
  simp_rw [(local_pair hx S _ hn u v w t).2.2]
  refine fibre_weight_cancel S _ (fun j => (local_pair hx S j hn u v w t).1) ?_
  intro a b z hz ho
  simp only [Pi.mul_apply]
  exact congrArg₂ (· * ·) (fibre_residual hx S a b hz ho u v)
    (fibre_residual hx S a b hz ho w t)

private theorem local_energy (u v w t : Model d₄) :
    Integrable (energyDensity hx S k u v w t) ∧
      (∫ z, energyDensity hx S k u v w t z) = (∫ z, diskDensity hx S k u v w t z) +
        π * ((∫ z, greenTerm hx S k u v w t z) - (∫ z, greenTerm hx S k u w v t z) +
          ∫ z, greenTerm hx S k u t v w z) := by
  have ha := (local_pair hx S k hn u v w t).2.1
  have hb := (local_pair hx S k hn u w v t).2.1
  have hc := (local_pair hx S k hn u t v w).2.1
  have hd := integrable_disk_density hx S k hn u v w t
  have he : energyDensity hx S k u v w t = fun z => diskDensity hx S k u v w t z +
      π * (greenTerm hx S k u v w t z - greenTerm hx S k u w v t z +
        greenTerm hx S k u t v w z) := by
    funext z
    by_cases hz : (wt₅) z = 0
    · simp [energyDensity,diskDensity,greenTerm,hz]
    have ho : ∀ a, (S.disk k).point z ≠ (Y).prestable.marks a :=
      fun a => False.elim (by have h := a.isLt; omega)
    rw [energy_point hx S k (S.weight_inner k (subset_tsupport _ hz)) ho,sub_add_cancel]
  rw [he]
  refine ⟨hd.add (((ha.sub hb).add hc).const_mul π),?_⟩
  have hq : Integrable (fun z => greenTerm hx S k u v w t z - greenTerm hx S k u w v t z) :=
    ha.sub hb
  rw [← integral_sub ha hb,← integral_add hq hc,← integral_const_mul]
  exact integral_add hd (((ha.sub hb).add hc).const_mul π)

theorem disk_energy (u v w t : Model d₄) :
    (∀ k, Integrable (energyDensity hx S k u v w t)) ∧
      (∑ k, ∫ z, energyDensity hx S k u v w t z) =
        ∑ k, ∫ z, diskDensity hx S k u v w t z := by
  refine ⟨fun k => (local_energy hx S k hn u v w t).1,?_⟩
  simp_rw [(local_energy hx S _ hn u v w t).2]
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_add_distrib,
    Finset.sum_sub_distrib,green_sum hx S hn,green_sum hx S hn,green_sum hx S hn]
  ring

theorem hyperbolic_energy :
    ∀ᶠ j in atTop, ∀ u v w t : Model d₄,
      π ^ 3 * (∑ k, ∫ z : ℂ, diskCube hx S k (approximation N₄ j) u v w t z) =
        6 * (∑ k, ∫ z : ℂ, energyDensity hx S k u v w t z) := by
  filter_upwards [hyperbolic_fibre hx S hn] with j hj u v w t
  rw [(disk_energy hx S hn u v w t).2]
  exact (hj u v w t).2

end
end Drop.Genus
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
