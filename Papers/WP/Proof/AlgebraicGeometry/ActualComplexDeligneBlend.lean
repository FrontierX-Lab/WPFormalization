import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneExcisionField

/-! Interpolate two smooth fields using an invariant cutoff on a family of disks. -/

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

def blend (w g g' : Relative.Field (U)) : Relative.Field (U) where
  val i p := g.val i p + w.val i p * (g'.val i p - g.val i p)
  smooth i := (g.smooth i).add ((w.smooth i).mul ((g'.smooth i).sub (g.smooth i)))
  agree i j z hz := (g.agree i j z hz).add
    ((w.agree i j z hz).mul ((g'.agree i j z hz).sub (g.agree i j z hz)))

theorem first_congr (g g' f : Relative.Field (U)) (A : Relative.Curvature (U))
    {i : Fin S.size} {z : ℂ} (h : restrict x (g.val i) =ᶠ[𝓝 z] restrict x (g'.val i)) :
    ((Display.full g A f).slice x).value i z = ((Display.full g' A f).slice x).value i z := by
  unfold Slice.value Slice.residual
  change restrict x (g.val i) z * _ + _ *
    (_ - hessian Radial.J (restrict x (g.val i)) 1 Complex.I z) =
    restrict x (g'.val i) z * _ + _ *
    (_ - hessian Radial.J (restrict x (g'.val i)) 1 Complex.I z)
  rw [h.self_of_nhds,Relative.congr Radial.J h]
  rfl

theorem replace_first (g f g' : Relative.Field (U)) (A : Relative.Curvature (U))
    (h : ∀ i z, (U).weight i i (x, z) ≠ 0 →
      ((Display.full f A g).slice x).residual i z ≠ 0 →
        g'.val i (x, z) = g.val i (x, z)) :
    (Display.full g' A f).potential x = (Display.full g A f).potential x := by
  rw [(S.display_symmetry R hx he hY hZ g' f A).eq_of_nhds,
    (S.display_symmetry R hx he hY hZ g f A).eq_of_nhds]
  exact S.replace_second R hx he hY hZ f g g' A h

end System
end Fibre
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
