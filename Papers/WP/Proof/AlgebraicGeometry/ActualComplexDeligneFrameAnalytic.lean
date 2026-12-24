import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneFrameReading

/-! Analytic functions on the actual chart of the extra marking, from
any homogeneous section and any logarithmic frame over the base open. -/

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
variable [IsOpenImmersion p] {z : ℂ} {m : ℕ}

theorem near_frame (hz : z ∈ closedBall (0 : ℂ) D.disk.r)
    {i : Fin I} (hi : inFrame G ((t) (D.a z)) i) :
    ∀ᶠ v in 𝓝 (D.a z), inFrame G ((t) v) i :=
  D.lifted_open R hx p s hs (U := charts G i) hz hi

theorem analytic_reading (hz : z ∈ closedBall (0 : ℂ) D.disk.r)
    {i : Fin I} (hi : inFrame G ((t) (D.a z)) i) (r : actualStablePowerPiece G m) :
    AnalyticAt ℂ (fun v => Deligne.Split.Vanishing.reading G r i ((t) v)) (D.a z) :=
  D.reading_analytic R hx p s hs _ hz hi.inside

theorem analytic_turn (hz : z ∈ closedBall (0 : ℂ) D.disk.r)
    {i l : Fin I} (hi : inFrame G ((t) (D.a z)) i) (hl : inFrame G ((t) (D.a z)) l) :
    AnalyticAt ℂ (fun v => turn G i l ((t) v)) (D.a z) :=
  D.reading_analytic R hx p s hs _ hz (hi.both hl)

end Patch
end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
