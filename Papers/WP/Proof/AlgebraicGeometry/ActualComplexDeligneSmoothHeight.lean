import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneSolutionReading

/-! The unique energy and its transformation law over the smooth locus. -/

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
variable {a' b' : ℕ} {t u : ℝ}
    {P₁ : Resolved ((k₀ j').read ((P j').coordinates.point x')) a b c}
    {P₂ : Resolved ((k₀ j).read ((P j).coordinates.point x)) a' b' w}

def smoothHeight (F : Projection (stableSystem hr) Q P)
    (h₂ : Evaluation.GeometricSolution (C₀) P₂) : ℝ :=
  (solution_reading R hx he hY hZ m F h₂).exists.choose

theorem smoothHeight_spec (F : Projection (stableSystem hr) Q P)
    (h₂ : Evaluation.GeometricSolution (C₀) P₂) :
    WideReadings R hx he hY hZ m F P₂ (Iso.refl _) (smoothHeight R hx he hY hZ m F h₂) :=
  (solution_reading R hx he hY hZ m F h₂).exists.choose_spec

theorem smoothHeight_eq (h₂ : Evaluation.GeometricSolution (C₀) P₂)
    (hu : WideReadings R hx he hY hZ m F P₂ (Iso.refl _) u) :
    smoothHeight R hx he hY hZ m F h₂ = u :=
  wide_unique R hx he hY hZ m (smoothHeight_spec R hx he hY hZ m F h₂) hu

theorem smoothHeight_related (α : (C₁) ⟶ (C₀))
    (h₁ : Evaluation.GeometricSolution (C₁) P₁) (h₂ : Evaluation.GeometricSolution (C₀) P₂)
    (F : Projection (stableSystem hr) Q P) :
    Related («k» := k₀) (i := j') (j := j) (x := x') (y := x)
      P₁.norm.data P₂.norm.data α (smoothHeight R hx' he hY hZ m F h₁)
        (smoothHeight R hx he hY hZ m F h₂) :=
  wide_related R hx he hY hZ m hx' α h₁ h₂ F (smoothHeight_spec R hx' he hY hZ m F h₁)
    (smoothHeight_spec R hx he hY hZ m F h₂)

theorem smoothHeight_adjusted (α : (C₁) ⟶ (C₀))
    (h₁ : Evaluation.GeometricSolution (C₁) P₁) (h₂ : Evaluation.GeometricSolution (C₀) P₂)
    (F : Projection (stableSystem hr) Q P) :
    Real.exp (smoothHeight R hx' he hY hZ m F h₁) / Complex.normSq c =
      Complex.normSq (detScalar α k₀) *
        (Real.exp (smoothHeight R hx he hY hZ m F h₂) / Complex.normSq w) := by
  have h := (smoothHeight_related R hx he hY hZ m hx' α h₁ h₂ F).adjusted
  rw [← P₁.adjust,← P₂.adjust] at h
  exact h

end System
end Fibre
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
