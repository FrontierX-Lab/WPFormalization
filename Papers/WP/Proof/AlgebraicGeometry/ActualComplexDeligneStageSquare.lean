import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneIteratedPull
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneStageHom

/-! Compare iterated pullbacks using the entire maps on section algebras. -/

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

theorem iterate_square {A B C D : StableMarkedCurveFamily k g n}
    (f : A ≅ B) (f' : C ≅ D) (a : D ⟶ B) (β : C ⟶ A)
    (hβ : β = f'.hom ≫ a ≫ f.inv)
    {L L' : Type} [CommRing L] [CommRing L']
    (u : L →+* ringOf A) (v : L' →+* ringOf C)
    (r : L →+* ringOf B) (s : L' →+* ringOf D)
    (hr : r = (forward f).comp u) (hs : s = (forward f').comp v)
    (x : L) (y : L') (h : r x = forward (asFamilyIso a) (s y)) :
    u x = forward (asFamilyIso β) (v y) := by
  rw [hr,hs,RingHom.comp_apply,RingHom.comp_apply] at h
  subst β
  exact compare_iterated f f' a (u := u x) (v := v y) h

end System
end Fibre
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
