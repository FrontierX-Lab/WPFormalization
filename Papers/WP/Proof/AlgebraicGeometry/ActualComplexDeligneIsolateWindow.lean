import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneFrameTracks
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneFrameEnergy

/-! Isolate all four divisors and the old markings on one actual disk system. -/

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
variable {P₁ : DetFrames P} {W : NormalWindow P₁ j} (hw : x ∈ W.domain)
local notation "P₂" => NormalWindow.solution W x hw
local notation "C₀" => Pieces.curve P j x

def windowSites : Set (Point (C₀).prestable.curve) :=
  Evaluation.locus (P₂).norm.data ∪ Evaluation.support (P₂).H ∪ Evaluation.support (P₂).I ∪
    Set.range (C₀).prestable.marks

include he hY hZ in
theorem exists_window_system (F : Projection (stableSystem hr) Q P)
    (hg : Evaluation.GeometricSolution (C₀) (P₂)) :
    ∃ S : System F (C₀), S.Isolates (windowSites hw) := by
  have h₀ := (Evaluation.SimplePair.realized hg).finite
  have h₁ := hg.2.2.1.finite (by decide)
  have h₂ := hg.2.2.2.finite (by decide)
  exact exists_isolating hr F (C₀) he hY hZ
    (((h₀.union h₁).union h₂).union (Set.finite_range _))

omit [Smooth (C₀).prestable.projection] in
theorem Isolates.marked (h : S.Isolates (windowSites hw)) :
    S.Isolates (Set.range (C₀).prestable.marks) :=
  fun i z hz ht => h i z hz (Or.inr ht)

end System

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
