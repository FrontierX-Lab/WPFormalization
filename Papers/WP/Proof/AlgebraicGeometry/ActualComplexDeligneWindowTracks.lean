import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneIsolateWindow
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneFrameFitted

/-! Match all four terms in one and the same fitted window with their moving roots. -/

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
variable {r : Fin S.size}

local notation "C₀" => Pieces.curve P j x
local notation "T" => System.disk S r

variable {k₀ : DetFrames P} {x₀ : Model d}
    {M : Symbol.Germ B (k₀ j) (P j).coordinates x₀}
    {W : NormalWindow k₀ j} (hW : Evaluation.Realizes M W) (hw : x ∈ W.domain)


def Rooted {a b : ℕ} (A : Cut (C₀) a b) (v : actualStablePowerPiece G a) : Prop :=
  ∃ l : Labels S A, Nonempty (Tracks l x (H.coefficient v))

include hW hw in
theorem window_tracks
    (h : ∀ᶠ y in 𝓝 x, M.point y ≫ M.p = (P j).coordinates.point y)
    (J : FrameGauge S R hx M.p M.point h he hY hZ m)
    (ht : S.Isolates (windowSites hw)) :
    let q := W.solution x hw
    J.Rooted q.norm.data.cubic (main M.seed.terms).cubic ∧
    J.Rooted q.norm.data.quad (main M.seed.terms).quad ∧
    J.Rooted q.H (other M.seed.terms).cubic ∧
    J.Rooted q.I (other M.seed.terms).quad := by
  let _ := M.open_map
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hW.equations x hw
  obtain ⟨g₁,g₂,g₃,g₄⟩ := hW.geometric x hw
  let q := W.solution x hw
  let X := (k₀ j).read ((P j).coordinates.point x)
  refine ⟨J.all_roots _ _ h₁ (by decide) X q.norm.allowed.cubic g₁ ?_,
    J.all_roots _ _ h₂ (by decide) X q.norm.allowed.quad g₂ ?_,
    J.all_roots _ _ h₃ (by decide) X q.hH g₃ ?_,
    J.all_roots _ _ h₄ (by decide) X q.hI g₄ ?_⟩
  · exact fun i b hb hu => ht i b hb (Or.inl (Or.inl (Or.inl (Or.inl hu))))
  · exact fun i b hb hu => ht i b hb (Or.inl (Or.inl (Or.inl (Or.inr hu))))
  · exact fun i b hb hu => ht i b hb (Or.inl (Or.inl (Or.inr hu)))
  · exact fun i b hb hu => ht i b hb (Or.inl (Or.inr hu))

end FrameGauge
end System
end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
