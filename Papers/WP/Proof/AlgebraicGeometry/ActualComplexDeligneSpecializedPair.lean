import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneFourEquations

/-! The two sets of specialized equations give a comparison for each power pair. -/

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

def SpecializedPair (h : s x ≫ p = (P j).coordinates.point x)
    (h' : s' x' ≫ p' = (P j').coordinates.point x')
    (α : (C₁) ⟶ (C₀)) (v : PowerPair G) (v' : PowerPair G') : Prop :=
  let u := specializeAt base p (s x) h
  let u' := specializeAt base' p' (s' x') h'
  u v.cubic.val = forward (asFamilyIso α) (u' v'.cubic.val) ∧
    u v.quad.val = forward (asFamilyIso α) (u' v'.quad.val)

theorem FourEquations.compare {X₂ : Triple (C₁)} {P₂ : Resolved X₂ a b c}
    (α : (C₁) ⟶ (C₀))
    (hv : FourEquations h v q (asFamilyIso α) P₂)
    (hv' : FourEquations h' v' q' (Iso.refl _) P₂) :
    SpecializedPair h h' α v v' ∧ SpecializedPair h h' α q q' := by
  simp only [FourEquations,forward_id,RingHom.id_apply] at hv hv'
  simp only [SpecializedPair,hv'.1,hv'.2.1,hv'.2.2.1,hv'.2.2.2]
  exact ⟨⟨hv.1,hv.2.1⟩,hv.2.2⟩

end System

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
