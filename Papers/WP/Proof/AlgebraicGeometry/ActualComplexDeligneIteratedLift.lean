import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneIteratedPoint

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

theorem lift_disk (D : Patch F (C₀)) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) D.disk.r)
    (u : Lift hr (H₀))
    (hu : u.point ≫ pullback.fst (G).prestable.projection (s x) =
      D.lifted R hx p s hs (D.a z)) :
    u.point ≫ (Tail.stage base p (s x) _ hs.self_of_nhds).hom.iso.hom = D.disk.point z := by
  let a := (Tail.stage base p (s x) _ hs.self_of_nhds).hom
  apply pullback.hom_ext
  · rw [Category.assoc,Tail.stage_fst,← Category.assoc,hu]
    exact (D.lifted_at R hx p s hs hz).1
  · change (u.point ≫ a.iso.hom) ≫ (C₀).prestable.projection =
      D.disk.point z ≫ (C₀).prestable.projection
    rw [Category.assoc,a.hom_over,u.section_eq,D.disk.ground_eq hz]

end System
end Fibre
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
