import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneIteratedLift
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneIteratedStage

/-! Identify the point on the iterated fibre with the point in the disk. -/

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

local notation "base" => StableMarkedFamilyOver.family (P.family j)
local notation "G" => cartesianStableFamily base p
open Deligne Deligne.Symbol Moving Moving.FibreIntegral Moving.FibreIntegral.Relative
open Relative.Density Plane FrameGauge

local notation "C₀" => Pieces.curve P j x

variable {a b : ℕ} {c w : ℂ} {X₀ : Triple C} {X₁ : Triple (P.curve j x)}
    {P₀ : Resolved X₀ a b c} {Q₀ : Resolved X₁ a b w} {α : C ≅ (P.curve j x)}

variable {p s} {h : s x ≫ p = (P j).coordinates.point x}
    {v q : PowerPair (cartesianStableFamily (P.family j).family p)}


variable {j' : Index Y} {x' : Model d}
    {B' : Type} [CommRing B'] {p' : pt B' ⟶ (P.family j').base}
    {s' : Model d → Point (pt B')}
    {h' : s' x' ≫ p' = (P j').coordinates.point x'}
    {v' q' : PowerPair (cartesianStableFamily (P.family j').family p')}

local notation "base'" => StableMarkedFamilyOver.family (P.family j')
local notation "G'" => cartesianStableFamily base' p'
local notation "C₁" => Pieces.curve P j' x'


local notation "H₀" => cartesianStableFamily G (s x)
local notation "H₁" => cartesianStableFamily G' (s' x')
local notation "E₀" => Tail.stage base p (s x) _ h
local notation "E₁" => Tail.stage base' p' (s' x') _ h'

theorem iterated_point {j' : Index Y} {x' : Model d}
    {B' : Type} [CommRing B'] {p' : pt B' ⟶ (P.family j').base}
    {s' : Model d → Point (pt B')}
    (hx' : x' ∈ (P j').coordinates.domain)
    (hs' : ∀ᶠ y in 𝓝 x', s' y ≫ p' = (P j').coordinates.point y)
    (a : P.curve j' x' ⟶ (C₀)) (D : Patch F (C₀)) (E : Patch F (P.curve j' x'))
    {z w : ℂ} (hz : z ∈ closedBall (0 : ℂ) D.disk.r)
    (hw : w ∈ closedBall (0 : ℂ) E.disk.r) (he : D.disk.point z = E.disk.point w ≫ a.iso.hom)
    (u : Lift hr (H₀)) (u' : Lift hr
      (cartesianStableFamily (cartesianStableFamily (P.family j').family p') (s' x')))
    (hu : u.point ≫ pullback.fst (G).prestable.projection (s x) =
      D.lifted R hx p s hs (D.a z))
    (hu' : u'.point ≫ pullback.fst
      (cartesianStableFamily (P.family j').family p').prestable.projection (s' x') =
        E.lifted R hx' p' s' hs' (E.a w)) :
    u'.point ≫ ((Tail.stage (P.family j').family p' (s' x') _ hs'.self_of_nhds).hom ≫
      a ≫ (Tail.stage base p (s x) _ hs.self_of_nhds).inv).iso.hom = u.point := by
  apply stage_point (Tail.stage base p (s x) _ hs.self_of_nhds)
    (Tail.stage (P.family j').family p' (s' x') _ hs'.self_of_nhds) a
  rw [← Category.assoc,lift_disk R hx' hs' E hw u' hu',lift_disk R hx hs D hz u hu,he]

end System
end Fibre
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
