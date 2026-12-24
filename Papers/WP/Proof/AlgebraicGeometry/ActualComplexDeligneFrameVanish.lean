import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneFrameSimple
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneDiskNonvanishing

/-! The central vanishing set of the true coefficient is exactly the prescribed support. -/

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
local notation "G" => cartesianStableFamily base p
local notation "I" => ActualStableLogarithmicFiniteFramesArbitraryBase.size
  (actualStableLogarithmicFiniteFrames_arbitraryBase G)
local notation "D" r => System.patch S r
local notation "K" r => closedBall (0 : ℂ) (Disk.r (S.disk r))
local notation "t" r => Patch.lifted (D r) R hx p s hs
local notation "L" r => Patch.sheet (D r) R hx he hY hZ
local notation "N" r:max l:max => Patch.cross (D r) (D l) R hx he hY hZ

namespace FrameGauge

variable {S R hx p s hs he hY hZ m}
    (H : FrameGauge S R hx p s hs he hY hZ m)
    {z : ℂ}

local notation "u" => Deligne.Split.Vanishing.reading


open Deligne Deligne.Symbol Moving
variable [IsOpenImmersion p] {r : Fin S.size}

local notation "U₀" => specialization p s hs
local notation "C₀" => Pieces.curve P j x
local notation "T" => System.disk S r

theorem scaled_support {a b : ℕ} (v : actualStablePowerPiece G a)
    (C : Cut (C₀) a b) (hv : (U₀) v.val = C.eqn) (ha : 0 < a)
    (X : Triple (C₀)) (h : Good C) (hg : Evaluation.Geometric C)
    (hz : z ∈ ball (0 : ℂ) (T).r) :
    H.scaled r v ((L r) (x, z)) = 0 ↔ (T).point z ∈ Evaluation.support C := by
  obtain ⟨l,hl⟩ := inFrame.exists_at (C₀) ((T).point z)
  obtain ⟨c,_,hn,heq⟩ := H.central hz hl
  have h₁ := ball_subset_closedBall hz
  rw [(D r).sheet_at R hx he hY hZ h₁,(heq v C hv).self_of_nhds,
    mul_eq_zero_iff_left (pow_ne_zero _ hn)]
  exact Evaluation.coeff_zero_iff X hr h ha hg h₁ hl.inside

end FrameGauge
end System
end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
