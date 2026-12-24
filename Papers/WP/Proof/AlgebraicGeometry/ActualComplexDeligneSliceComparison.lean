import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneFollowsSlice

/-! All three ingredients of the fibre integral agree in coordinates centred at the new fibre. -/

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
    {V : Q.Pairs} (m : Hermitian.Metric (line V 0))

local notation "base" => StableMarkedFamilyOver.family (P.family j)
local notation "G" => cartesianStableFamily base p
local notation "I" => ActualStableLogarithmicFiniteFramesArbitraryBase.size
  (actualStableLogarithmicFiniteFrames_arbitraryBase G)
local notation "D" r => System.patch S r
local notation "K" r => closedBall (0 : ℂ) (Disk.r (S.disk r))
local notation "t" r => Patch.lifted (D r) R hx p s hs
local notation "L" r => Patch.sheet (D r) R hx he hY hZ
local notation "N" r:max l:max => Patch.cross (D r) (D l) R hx he hY hZ


open Deligne Deligne.Symbol Moving Moving.FibreIntegral Moving.FibreIntegral.Relative
open Relative.Density Plane FrameGauge

local notation "C₀" => Pieces.curve P j x
local notation "U" T => familyCover T R hx he hY hZ

local notation "𝒟" r => Patch.awaySet (D r) R hx p s hs
local notation "A₀" r => Patch.extendAway (D r) R hx p s hs
local notation "Λ" => fun r => Patch.logarithmic (D r) R hx p s hs
local notation "pr" => PointedPrestableFamily.projection
  (StableMarkedCurveFamily.prestable (StableMarkedFamilyOver.family (P.family j)))
local notation "H₀" => cartesianStableFamily G (s x)

variable [IsOpenImmersion p]
    [Smooth (cartesianStableFamily (P.family j).family p).prestable.projection]
    (hS : S.Isolates (Set.range (P.curve j x).prestable.marks))

local notation "J₀" => System.isolatedGauge S R hx p s hs he hY hZ m hS
open Vertical

local notation "H" r => Patch.familyPoint (D r) R hx he hY hZ

theorem slice_comparison {v q : PowerPair G} {g f : Relative.Field (U S)} {η φ : ℝ → ℝ}
    {A : Relative.Curvature (U S)}
    (ha : S.Framed R hx he hY hZ m A)
    (hg : (J₀).Follows v g η) (hf : (J₀).Follows q f φ) :
    ∀ᶠ y in 𝓝 x, ∀ (h : S.RegularSlice R hx he hY hZ y)
      (hy : y ∈ (P j).coordinates.domain)
      (hs' : ∀ᶠ a in 𝓝 y, s a ≫ p = (P j).coordinates.point a)
      (_ : Smooth (P.curve j y).prestable.projection)
      (T : System F (P.curve j y)) (hT : T.Isolates (Set.range (P.curve j y).prestable.marks))
      (g' f' : Relative.Field (T.familyCover R hy he hY hZ))
      (A' : Relative.Curvature (T.familyCover R hy he hY hZ)),
      T.Framed R hy he hY hZ m A' →
      (T.isolatedGauge R hy p s hs' he hY hZ m hT).Follows v g' η →
      (T.isolatedGauge R hy p s hs' he hY hZ m hT).Follows q f' φ →
      ∀ i l z, z ∈ (h.sliceChange hy T i l).source →
        g.val i (y, z) = g'.val l (y, h.sliceChange hy T i l z) ∧
        f.val i (y, z) = f'.val l (y, h.sliceChange hy T i l z) ∧
        A.vertical y i z = |(fderiv ℝ (h.sliceChange hy T i l) z).det| *
          A'.vertical y l (h.sliceChange hy T i l z) := by
  filter_upwards [S.follows_slice R hx p s hs he hY hZ m hS v hg,
    S.follows_slice R hx p s hs he hY hZ m hS q hf,
    ha.slice_change_curvature S R hx he hY hZ m] with y hv hq hc
  intro h hy hs' hy' T hT g' f' A' ha' hg' hf' i l z hz
  exact ⟨hv h hy hs' hy' T hT g' hg' i l z hz,hq h hy hs' hy' T hT f' hf' i l z hz,
    hc h hy hy' T A' ha' i l z hz⟩

end System

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
