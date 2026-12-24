import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneSeparatedOrigins
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneWindowEnergy
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDelignePointComparison

/-! Distinct analytic roots of any one term give distinct points of all nearby fibres. -/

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

local notation "base" => StableMarkedFamilyOver.family (P.family j)
local notation "G" => cartesianStableFamily base p
local notation "I" => ActualStableLogarithmicFiniteFramesArbitraryBase.size
  (actualStableLogarithmicFiniteFrames_arbitraryBase G)
local notation "D" r => System.patch S r
local notation "K" r => closedBall (0 : ℂ) (Disk.r (S.disk r))
local notation "t" r => Patch.lifted (D r) R hx p s hs
local notation "L" r => Patch.sheet (D r) R hx he hY hZ
local notation "N" r:max l:max => Patch.cross (D r) (D l) R hx he hY hZ


open Deligne Deligne.Symbol Moving

local notation "C₀" => Pieces.curve P j x
local notation "B₀" i => Patch.familyPoint (D i) R hx he hY hZ

variable {S R hx he hY hZ}

theorem Tracks.family_injective {a b : ℕ} {A : Cut (C₀) a b} {L₁ : Labels S A}
    {v : Fin S.size → Model d × ℂ → ℂ} (J : Tracks L₁ x v) :
    ∀ᶠ y in 𝓝 x, Function.Injective
      (fun i => (B₀ (L₁.index i)) (y, J.root i y)) := by
  have h (i) : Tendsto (fun y => (y, J.root i y)) (𝓝 x) (𝓝 (x, (0 : ℂ))) := by
    rw [← J.origin i]
    exact tendsto_id.prodMk_nhds (J.analytic i).continuousAt.tendsto
  have hn (i l : Fin b) : ∀ᶠ y in 𝓝 x,
      (B₀ (L₁.index i)) (y,J.root i y) = (B₀ (L₁.index l)) (y,J.root l y) → i = l := by
    by_cases heq : i = l
    · exact Eventually.of_forall fun _ _ => heq
    have hne : (S.disk (L₁.index i)).point 0 ≠ (S.disk (L₁.index l)).point 0 :=
      fun he => heq (L₁.index.injective (S.distinct he))
    have hd := (D (L₁.index i)).separate_pair R hx he hY hZ (D (L₁.index l)) hne
    exact (((h i).prodMk_nhds (h l)).eventually hd).mono fun _ hh he' => (hh he').elim
  filter_upwards [eventually_all.mpr fun i => eventually_all.mpr (hn i)] with y hy
  exact fun {i l} => hy i l

end System

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
