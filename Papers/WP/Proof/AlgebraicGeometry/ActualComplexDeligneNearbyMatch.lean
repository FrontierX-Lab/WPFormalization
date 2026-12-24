import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneMatchOnSlice
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneSliceChangeCurvature
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetDiskIsomorphicHeight

/-! The height of a moving fibre can be computed in a fresh system at that fibre. -/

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

omit [∀ a, LocallyOfFiniteType (Z a).ground] in
theorem nearby_match (g f : Relative.Field (U)) (A : Relative.Curvature (U)) :
    ∀ᶠ y in 𝓝 x, ∀ (h : S.RegularSlice R hx he hY hZ y)
      (hy : y ∈ (P j).coordinates.domain) (_ : Smooth (P.curve j y).prestable.projection)
      (T : System F (P.curve j y)) (g' f' : Relative.Field (T.familyCover R hy he hY hZ))
      (A' : Relative.Curvature (T.familyCover R hy he hY hZ)),
      (∀ i r z, z ∈ (h.sliceChange hy T i r).source →
        let δ := h.sliceChange hy T i r
        g.val i (y, z) = g'.val r (y, δ z) ∧ f.val i (y, z) = f'.val r (y, δ z) ∧
        A.vertical y i z = |(fderiv ℝ δ z).det| * A'.vertical y r (δ z)) →
      (Display.full g A f).potential y = (Display.full g' A' f').potential y := by
  filter_upwards [S.complete_slices R hx he hY hZ] with y hc
  intro h hy hs' T g' f' A' comp
  rw [Display.read,Display.read]
  exact (h.matchOnSlice (T.regular_centre R hy he hY hZ)
    ((Display.full g A f).slice y) ((Display.full g' A' f').slice y)
    (hc h) (T.complete_centre R hy he hY hZ) comp).equal

end System
end Fibre
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
