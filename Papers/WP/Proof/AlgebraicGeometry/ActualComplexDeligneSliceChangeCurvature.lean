import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneSliceChange
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneSliceCurvature

/-! Vertical curvature on a fixed nearby fibre in coordinates from two centres. -/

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
    [∀ a, LocallyOfFiniteType (Z a).ground]
    {l : Fin (n + 1)} {V : Q.Pairs} (m : Hermitian.Metric (line V l))

open Moving Moving.FibreIntegral Moving.FibreIntegral.Relative
open Relative.Density

local notation "U" => familyCover S R hx he hY hZ
local notation "L" i => Patch.sheet (S.patch i) R hx he hY hZ
local notation "H" i => Patch.familyPoint (S.patch i) R hx he hY hZ

theorem Framed.slice_change_curvature {A : Relative.Curvature (U)}
    (ha : S.Framed R hx he hY hZ m A) :
    ∀ᶠ y in 𝓝 x, ∀ (h : S.RegularSlice R hx he hY hZ y)
      (hy : y ∈ (P j).coordinates.domain) (_ : Smooth (P.curve j y).prestable.projection)
      (T : System F (P.curve j y)) (A' : Relative.Curvature (T.familyCover R hy he hY hZ)),
      T.Framed R hy he hY hZ m A' →
      ∀ i r z, z ∈ (h.sliceChange hy T i r).source →
      A.vertical y i z = |(fderiv ℝ (h.sliceChange hy T i r) z).det| *
        A'.vertical y r (h.sliceChange hy T i r z) := by
  filter_upwards [ha.slice_curvature S R hx he hY hZ m] with y hc
  intro h hy hs' T A' ha' i r z hz
  have hi := ((h.source hy T i r).mp hz).1
  have ht := (h.transfer hy T i r hz).1
  exact hc hy hs' T A' ha' i r _ z
    (ball_subset_closedBall (ball_subset_ball (S.disk i).small_lt.le hi))
    (ball_subset_ball (T.disk r).small_lt.le ht)
    (h.analytic hy T i r hz) (h.transfer_near hy T i r hz)

end System

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
