import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneAdaptedWindows
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneSpecializedPair

/-! A central height measured in an arbitrary affine presentation of the chosen fibre. -/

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




variable {a b : ℕ} {c : ℂ} {X₀ : Triple C}

def CentreReading (F : Projection (stableSystem hr) Q P) (P₀ : Resolved X₀ a b c)
    (α : C ≅ (C₀)) (φ : ℝ → ℝ) (t : ℝ) : Prop :=
  ∃ (T : System F (C₀)) (A : Relative.Curvature (U T)),
    T.Framed R hx he hY hZ m A ∧
    ∃ (hT : T.Isolates (Set.range (C₀).prestable.marks))
      (B : Type) (_ : CommRing B) (p : pt B ⟶ (P.family j).base) (_ : IsOpenImmersion p)
      (s : Model d → Point (pt B))
      (hs : ∀ᶠ y in 𝓝 x, s y ≫ p = (P j).coordinates.point y)
      (_ : Smooth (cartesianStableFamily base p).prestable.projection)
      (v q : PowerPair (cartesianStableFamily base p)) (g f : Relative.Field (U T)),
      let H := T.isolatedGauge R hx p s hs he hY hZ m hT
      FourEquations (P := P) (j := j) (s := s) hs.self_of_nhds v q α P₀ ∧
      H.Follows v g φ ∧ H.Follows q f φ ∧ t = (Display.full g A f).potential x

def WideReadings (F : Projection (stableSystem hr) Q P) (P₀ : Resolved X₀ a b c)
    (α : C ≅ (C₀)) (t : ℝ) : Prop :=
  ∃ b : ℝ, ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → φ 0 = 0 →
    Retains φ b → CentreReading R hx he hY hZ m F P₀ α φ t

end System
end Fibre
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
