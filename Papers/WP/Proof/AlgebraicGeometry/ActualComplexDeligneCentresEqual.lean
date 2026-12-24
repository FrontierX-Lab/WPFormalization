import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneCommonReadings
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneLocalReadings
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneSpecializedHeight

/-! The centre reading is independent of the chosen isolated system and affine lift. -/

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
open Deligne Deligne.Symbol Moving Moving.FibreIntegral Moving.FibreIntegral.Relative
open Relative.Density Plane FrameGauge

local notation "C₀" => Pieces.curve P j x
local notation "U" T => familyCover T R hx he hY hZ

variable {k₀ : DetFrames P} {x₀ : Model d}
    {M : Symbol.Germ B (k₀ j) (P j).coordinates x₀}
    {W : NormalWindow k₀ j}


variable {a b : ℕ} {c w : ℂ} {X₀ : Triple C}

variable {j' : Index Y} {x' : Model d} (hx' : x' ∈ (P j').coordinates.domain)
    [Smooth (P.curve j' x').prestable.projection]
local notation "C₁" => Pieces.curve P j' x'
variable {X₁ : Triple (P.curve j' x')} {X₂ : Triple (P.curve j x)}
    {P₁ : Resolved X₁ a b c} {P₂ : Resolved X₂ a b w} {t u : ℝ}

theorem centres_equal (α : (C₁) ⟶ (C₀)) {φ : ℝ → ℝ}
    (ht : CentreReading R hx' he hY hZ m F P₁ (Iso.refl _) φ t)
    (hu : CentreReading R hx he hY hZ m F P₁ (asFamilyIso α) φ u) : u = t := by
  obtain ⟨T,A',hA',hT,B',hB',p',hp',s',hs',hd',v',q',g',f',hv',hg',hf',rfl⟩ := ht
  obtain ⟨S,A,hA,hS,B,hB,p,hp,s,hs,hd,v,q,g,f,hv,hg,hf,rfl⟩ := hu
  obtain ⟨h₁,h₂⟩ := FourEquations.compare α hv hv'
  exact specialized_height (hs := hs) (hs' := hs') α hS hT h₁ h₂ hA hA' hg hg' hf hf'

theorem centres_self {φ : ℝ → ℝ}
    (ht : CentreReading R hx he hY hZ m F P₂ (Iso.refl _) φ t)
    (hu : CentreReading R hx he hY hZ m F P₂ (Iso.refl _) φ u) : t = u := by
  have hi : asFamilyIso (𝟙 (C₀)) = Iso.refl _ := Iso.ext rfl
  exact centres_equal R hx he hY hZ m hx (𝟙 _) hu (by rw [hi]; exact ht)

end System
end Fibre
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
