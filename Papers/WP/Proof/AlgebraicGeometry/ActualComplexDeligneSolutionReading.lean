import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneWideOverlap

/-! Canonical energy exists for any geometric solution at a smooth fibre. -/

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

theorem wide_related (α : (C₁) ⟶ (C₀))
    (h₁ : Evaluation.GeometricSolution (C₁) P₁) (h₂ : Evaluation.GeometricSolution (C₀) P₂)
    (F : Projection (stableSystem hr) Q P)
    (ht : WideReadings R hx' he hY hZ m F P₁ (Iso.refl _) t)
    (hu : WideReadings R hx he hY hZ m F P₂ (Iso.refl _) u) :
    Related («k» := k₀) (i := j') (j := j) (x := x') (y := x)
      P₁.norm.data P₂.norm.data α t u := by
  obtain ⟨rfl,rfl⟩ := Split.counts P₁.norm.data P₂.norm.data (asFamilyIso α)
  intro q hq
  obtain rfl := eq_of_heq hq
  exact wide_overlap R hx he hY hZ m hx' α h₁ h₂ (k₀ j) F ht hu

theorem solution_reading (F : Projection (stableSystem hr) Q P)
    (h₂ : Evaluation.GeometricSolution (C₀) P₂) :
    ∃! t : ℝ, WideReadings R hx he hY hZ m F P₂ (Iso.refl _) t := by
  obtain ⟨W,hW⟩ := adapted_windows k₀ hr
  obtain ⟨T,A,g,f,_,_,ht⟩ := adapted_reading R hx he hY hZ m hW F
  obtain ⟨B,hB,M,hM⟩ := hW.geometric j x hx
  let P₃ := (W.patch j x hx).solution x (W.contains j x hx)
  have h₃ := hM.geometric x (W.contains j x hx)
  obtain ⟨ha,hb⟩ := Split.counts P₂.norm.data P₃.norm.data (Iso.refl _)
  subst a' b'
  obtain ⟨t,hu⟩ := transfer_readings R hx he hY hZ m F h₂ h₃ ht
    (fun _ _ _ => centres_self R hx he hY hZ m)
  exact ⟨t,hu,fun _ hv => wide_unique R hx he hY hZ m hv hu⟩

end System
end Fibre
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
