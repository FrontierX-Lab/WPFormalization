import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneWeightedDifference

/-! The first summand can be changed locally where the reversed residual vanishes. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget

open WP.Geometry.Prestable WP.Geometry.Cohomology Pieces StableMarkedFamilyOver
open Clutch.Contract Filter
open scoped _root_.Topology ContDiff
local notation "k" => Spec (CommRingCat.of ℂ)

variable {g n d e : ℕ} {ι κ : Type} {Y : ι → Family g n} {Z : κ → Family g (n + 1)}

namespace Fibre

open Tail SepTree.Cutting

open Metric

variable {hr : 2 < 2 * g + n} {P : Pieces Y d} {Q : Pieces Z e}
    {F : Projection (stableSystem hr) Q P} {C : StableMarkedCurveFamily k g n}

namespace System

open Moving.FibreIntegral

variable {a : Index Y} {x : Model d} (S : System F (P.curve a x))
    (R : P.Pairs) (hx : x ∈ (P a).coordinates.domain)
    (he : e = d + 1) (hY : chartAtlas Y) (hZ : chartAtlas Z)
    [Smooth (P.curve a x).prestable.projection]
    [∀ i, SmoothOfRelativeDimension d (Y i).ground]



open Moving Moving.FibreIntegral Moving.FibreIntegral.Relative

local notation "U" => familyCover S R hx he hY hZ
local notation "L" i => Patch.sheet (S.patch i) R hx he hY hZ

local notation "I" i => Patch.i (S.patch i)
local notation "K" i => closedBall (0 : ℂ) (Disk.r (S.disk i))


open Relative.Density

open MeasureTheory

local notation "val₀" g:max A:max f:max => Slice.value (Display.slice (Display.full g A f) x)

def weighted (w g : Relative.Field (U)) (A : Relative.Curvature (U)) (f : Relative.Field (U)) :=
  ∑ i, ∫ z, (w.val i (x, z) * (U).weight i i (x, z)) * (val₀ g A f) i z

theorem weighted_first (w g g' f : Relative.Field (U)) (A : Relative.Curvature (U))
    (h : ∀ i z, (U).weight i i (x, z) ≠ 0 → w.val i (x, z) ≠ 0 →
      ((Display.full f A g).slice x).residual i z ≠ 0 → g'.val i (x, z) = g.val i (x, z))
    (ht : ∀ i z, (U).weight i i (x, z) ≠ 0 →
      restrict x (w.val i) =ᶠ[𝓝 z] 0 ∨ restrict x (w.val i) =ᶠ[𝓝 z] 1 ∨
      restrict x (g.val i) =ᶠ[𝓝 z] restrict x (g'.val i)) :
    S.weighted R hx he hY hZ w g' A f = S.weighted R hx he hY hZ w g A f := by
  let r := S.blend R hx he hY hZ w g g'
  have heq : (Display.full r A f).potential x = (Display.full g A f).potential x := by
    apply S.replace_first R hx he hY hZ g f r A
    intro i z hu hv
    change g.val i (x, z) + w.val i (x, z) * (g'.val i (x, z) - g.val i (x, z)) = _
    by_cases hw : w.val i (x, z) = 0
    · rw [hw,zero_mul,add_zero]
    rw [h i z hu hw hv,sub_self,mul_zero,add_zero]
  rw [Display.read,Display.read] at heq
  let p := (Display.full g A f).slice x
  refine weighted_difference p.cover.wt (fun i => restrict x (w.val i)) _ _ _
    p.cover.continuous p.cover.compact
    (fun i => (w.smooth i).continuous.comp (continuous_const.prodMk continuous_id))
    p.integrand ((Display.full g' A f).slice x).integrand
    ((Display.full r A f).slice x).integrand heq ?_
  intro i z hz
  have hh : restrict x (w.val i) =ᶠ[𝓝 z] 0 ∨
      restrict x (g.val i) =ᶠ[𝓝 z] restrict x (g'.val i) ∨
      restrict x (w.val i) =ᶠ[𝓝 z] 1 := (ht i z hz).imp_right Or.symm
  rcases hh with h₀|h₀|h₀
  · have ha : restrict x (r.val i) =ᶠ[𝓝 z] restrict x (g.val i) := by
      filter_upwards [h₀] with t ht'
      change w.val i (x,t) = 0 at ht'
      simp [r,blend,restrict,ht']
    rw [S.first_congr R hx he hY hZ r g f A ha,h₀.self_of_nhds,Pi.zero_apply,zero_mul]
    exact sub_self _
  · have ha : restrict x (r.val i) =ᶠ[𝓝 z] restrict x (g.val i) := by
      filter_upwards [h₀] with t ht'
      change g.val i (x,t) = g'.val i (x,t) at ht'
      simp [r,blend,restrict,ht']
    rw [S.first_congr R hx he hY hZ r g f A ha,
      ← S.first_congr R hx he hY hZ g g' f A h₀,sub_self,mul_zero]
  have ha : restrict x (r.val i) =ᶠ[𝓝 z] restrict x (g'.val i) := by
    filter_upwards [h₀] with t ht'
    change w.val i (x,t) = 1 at ht'
    simp [r,blend,restrict,ht']
  rw [S.first_congr R hx he hY hZ r g' f A ha,h₀.self_of_nhds,Pi.one_apply,one_mul]

end System
end Fibre
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
