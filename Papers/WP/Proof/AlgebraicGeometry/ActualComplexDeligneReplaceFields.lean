import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneDisplaySymmetry
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreDensityShrink
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneNearbyMatch

/-! A cutoff change may be made where the other potential has no residual curvature. -/

noncomputable section
set_option autoImplicit false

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

open Deligne.Split.Vanishing ArbitraryLogarithmic
local notation:max "pt " K:max => Spec (CommRingCat.of K)

variable {j : Index Y} {x : Model d}
    (S : System F (P.curve j x)) (R : P.Pairs) (hx : x ∈ (P j).coordinates.domain)
    {B : Type} [CommRing B] (p : pt B ⟶ (P.family j).base)
    (s : Model d → Point (pt B))
    (hs : ∀ᶠ y in 𝓝 x, s y ≫ p = (P j).coordinates.point y)
    (he : e = d + 1) (hY : chartAtlas Y) (hZ : chartAtlas Z)
    [Smooth (P.curve j x).prestable.projection]
    [∀ a, SmoothOfRelativeDimension d (Y a).ground]


open Moving Moving.FibreIntegral Moving.FibreIntegral.Relative
open Relative.Density

local notation "U" => familyCover S R hx he hY hZ
local notation "L" i => Patch.sheet (S.patch i) R hx he hY hZ
local notation "H" i => Patch.familyPoint (S.patch i) R hx he hY hZ

theorem replace_second (g f f' : Relative.Field (U)) (A : Relative.Curvature (U))
    (h : ∀ i z, (U).weight i i (x, z) ≠ 0 →
      ((Display.full g A f).slice x).residual i z ≠ 0 →
        f'.val i (x, z) = f.val i (x, z)) :
    (Display.full g A f').potential x = (Display.full g A f).potential x := by
  rw [Display.read,Display.read]
  let B₀ := (Display.full g A f').slice x
  exact ((Display.full g A f).slice x).shrink B₀.second B₀.continuous h

theorem replace_fields (g f g' f' : Relative.Field (U)) (A : Relative.Curvature (U))
    (h : ∀ i z, (U).weight i i (x, z) ≠ 0 →
      (g.val i (x, z) = g'.val i (x, z) ∧ ((Display.full g A f).slice x).residual i z = 0) ∨
      (f.val i (x, z) = f'.val i (x, z) ∧ ((Display.full f' A g).slice x).residual i z = 0)) :
    (Display.full g A f).potential x = (Display.full g' A f').potential x := by
  have h₁ := S.replace_second R hx he hY hZ g f f' A (by
    intro i z hw hr
    exact ((h i z hw).resolve_left fun p => hr p.2).1.symm)
  have h₂ := S.replace_second R hx he hY hZ f' g g' A (by
    intro i z hw hr
    exact ((h i z hw).resolve_right fun p => hr p.2).1.symm)
  rw [← h₁,(S.display_symmetry R hx he hY hZ g f' A).eq_of_nhds,← h₂]
  exact (S.display_symmetry R hx he hY hZ f' g' A).eq_of_nhds

end System
end Fibre
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
