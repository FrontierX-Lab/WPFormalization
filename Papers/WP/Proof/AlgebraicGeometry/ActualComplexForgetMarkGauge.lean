import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetMarkMetric

/-! An off-mark comparison determines the full relative cotangent gauge at every collision. -/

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

local notation "𝒟" r => Patch.awaySet (D r) R hx p s hs
local notation "A₀" r => Patch.extendAway (D r) R hx p s hs

variable [IsOpenImmersion p]
    [Smooth (cartesianStableFamily (P.family j).family p).prestable.projection]

variable (f : Fin S.size → Fin (actualStableLogarithmicFiniteFrames_arbitraryBase
    (cartesianStableFamily (P.family j).family p)).size → Model e → ℂ)

def gauge_of_away (h : S.agreesAway R hx p s hs f)
    (ht : S.turnsAway R hx p s hs f)
    (hm : S.metricAway R hx p s hs he hY hZ m f) :
    FrameGauge S R hx p s hs he hY hZ m where
  b r i := (A₀ r) (f r i)
  analytic r z hz i hi := (S.extend_facts R hx p s hs f h r z hz i hi).1
  nonzero r z hz i hi := (S.extend_facts R hx p s hs f h r z hz i hi).2.1
  transition r z hz i hi := by
    obtain ⟨u,ha,_,hq,ha'⟩ := h r z hz i hi
    exact (D r).extend_turn R hx p s hs hz hi ((D r).quotient_dense R hx p s hs hz hq)
      (f r) (ht r z hz i hi) ha ha'
  metric := S.extend_metric R hx p s hs he hY hZ m f h hm

end System
end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
