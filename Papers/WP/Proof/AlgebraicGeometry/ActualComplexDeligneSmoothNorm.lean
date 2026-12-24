import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneSmoothHeight

/-! Window-independent adjusted values on smooth fibres of an arbitrary geometric atlas. -/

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

variable {V₀ : NormalWindows k₀}

omit [Smooth (P.curve j x).prestable.projection]
    [∀ a, SmoothOfRelativeDimension d (Y a).ground] in
theorem at_solution (h : Evaluation.GeometricWindows V₀)
    {y : Model d} (hy : y ∈ (V₀.patch j x hx).domain) :
    Evaluation.GeometricSolution _ ((V₀.patch j x hx).solution y hy) := by
  obtain ⟨B,hB,M,hM⟩ := h j x hx
  exact hM.geometric y hy

def smoothNorm (F : Projection (stableSystem hr) Q P) (h : Evaluation.GeometricWindows V₀) :=
  Real.exp (smoothHeight R hx he hY hZ m F
    (at_solution hx h (V₀.contains j x hx))) / Complex.normSq ((V₀.patch j x hx).coeff x)

theorem smoothNorm_pos (F : Projection (stableSystem hr) Q P)
    (h : Evaluation.GeometricWindows V₀) : 0 < smoothNorm R hx he hY hZ m F h :=
  div_pos (Real.exp_pos _) (Complex.normSq_pos.mpr
    ((V₀.patch j x hx).window.nonzero (V₀.contains j x hx)))

theorem smoothNorm_eq (F : Projection (stableSystem hr) Q P)
    (h : Evaluation.GeometricWindows V₀) (h₂ : Evaluation.GeometricSolution (C₀) P₂) :
    smoothNorm R hx he hY hZ m F h =
      Real.exp (smoothHeight R hx he hY hZ m F h₂) / Complex.normSq w := by
  have h₁ := at_solution hx h (V₀.contains j x hx)
  have ht := (smoothHeight_related R hx he hY hZ m hx (𝟙 _) h₁ h₂ F).same
  rw [← ((V₀.patch j x hx).solution x (V₀.contains j x hx)).adjust,← P₂.adjust] at ht
  exact ht

theorem smoothNorm_change (α : (C₁) ⟶ (C₀))
    (F : Projection (stableSystem hr) Q P) (h : Evaluation.GeometricWindows V₀)
    {V₁ : NormalWindows k₀} (h' : Evaluation.GeometricWindows V₁) :
    smoothNorm R hx' he hY hZ m F h' =
      Complex.normSq (detScalar α k₀) * smoothNorm R hx he hY hZ m F h :=
  smoothHeight_adjusted R hx he hY hZ m hx' α
    (at_solution hx' h' (V₁.contains j' x' hx')) (at_solution hx h (V₀.contains j x hx)) F

end System
end Fibre
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
