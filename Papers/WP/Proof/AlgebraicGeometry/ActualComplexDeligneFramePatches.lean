import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneFrameAnalytic
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneFrameDistinct

/-! The original four equations on each disk are analytic in the full
marked atlas and have pairwise disjoint vanishing at every disk point. -/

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


namespace Patch

variable {j : Index Y} {x : Model d}
    (D : Patch F (P.curve j x)) (R : P.Pairs) (hx : x ∈ (P j).coordinates.domain)

local notation "J" => F.onIndex D.i
local notation "A" => R J j

open Deligne.Split.Vanishing ArbitraryLogarithmic
local notation:max "pt " K:max => Spec (CommRingCat.of K)

variable {B : Type} [CommRing B] (p : pt B ⟶ (P.family j).base)
    (s : Model d → Point (pt B))
    (hs : ∀ᶠ y in 𝓝 x, s y ≫ p = (P j).coordinates.point y)
local notation "t" => lifted D R hx p s hs
local notation "base" => StableMarkedFamilyOver.family (P.family j)
local notation "G" => cartesianStableFamily base p
local notation "I" => ActualStableLogarithmicFiniteFramesArbitraryBase.size
  (actualStableLogarithmicFiniteFrames_arbitraryBase G)
variable {z : ℂ} {m : ℕ}

open Deligne Deligne.Symbol

theorem seed_distinct (b : TripleFrame base) (H : High G)
    (L : Seed p b H (s x)) (hz : z ∈ closedBall (0 : ℂ) D.disk.r)
    {i : Fin I} (hi : inFrame G ((t) (D.a z)) i) :
    Distinct L.terms ((t) (D.a z)) i :=
  distinct_of_apart hi (D.lifted_at R hx p s hs hz).2 (seed_apart b H L)

variable [IsOpenImmersion p]

theorem frame_coefficients (b : TripleFrame base) (H : High G)
    (L : Seed p b H (s x)) (hz : z ∈ closedBall (0 : ℂ) D.disk.r) :
    ∃ i : Fin I, inFrame G ((t) (D.a z)) i ∧
      Distinct L.terms ((t) (D.a z)) i ∧
      ∀ (m : ℕ) (r : actualStablePowerPiece G m),
        AnalyticAt ℂ (fun v => Deligne.Split.Vanishing.reading G r i ((t) v)) (D.a z) := by
  obtain ⟨i,hi⟩ := inFrame.exists_at G ((t) (D.a z))
  exact ⟨i,hi,D.seed_distinct R hx p s hs b H L hz hi,
    fun _ r => D.analytic_reading R hx p s hs hz hi r⟩

end Patch
end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
