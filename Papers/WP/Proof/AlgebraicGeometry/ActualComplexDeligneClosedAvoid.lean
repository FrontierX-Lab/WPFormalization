import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneWindowRepresentative

/-! Test disjointness of arbitrary lifts at every point of the closed patch. -/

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


variable [IsOpenImmersion p]
open Deligne Deligne.Symbol Moving Moving.FibreIntegral Moving.FibreIntegral.Relative

local notation "U" => familyCover S R hx he hY hZ


local notation "C₀" => Pieces.curve P j x
local notation "B₀" i => Patch.familyPoint (D i) R hx he hY hZ
local notation "pr" => PointedPrestableFamily.projection
  (StableMarkedCurveFamily.prestable (StableMarkedFamilyOver.family (P.family j)))

open Plane InnerProductSpace

local notation "raw₀" g₁:max q:max i:max =>
  Plane.raw (g₁ i) (coefficient H (PowerPair.cubic q) i) (coefficient H (PowerPair.quad q) i)

local notation "W₀" i => Relative.Cover.weight (U) i i


open Relative.Density

variable {r : Fin S.size}

omit [∀ a, LocallyOfFiniteType (Z a).ground]
    [∀ a, SmoothOfRelativeDimension d (Y a).ground] [Smooth (P.curve j x).prestable.projection] in
theorem central_support {a b : ℕ} (v : actualStablePowerPiece G a) (A : Cut (C₀) a b)
    (hv : specialization p s hs v.val = A.eqn)
    (ha : 0 < a) (X₀ : Triple (C₀)) (hg : Good A) (ht : Evaluation.Geometric A)
    (hz : z ∈ (K r)) {i : Fin I} (hi : inFrame G ((t r) ((D r).a z)) i)
    (hn : u G v i ((t r) ((D r).a z)) = 0) :
    (S.disk r).point z ∈ Evaluation.support A := by
  obtain ⟨l,hl⟩ := inFrame.exists_at (C₀) ((S.disk r).point z)
  obtain ⟨c,_,hc⟩ := point_comparison base p (s x) hs.self_of_nhds
    ((D r).lifted_at R hx p s hs hz).1 hi hl
  have h := hc v A hv
  rw [hn,mul_zero] at h
  exact Evaluation.support_of_read_zero X₀ hr hg ha ht ((S.disk r).ground_eq hz) hl h

omit [∀ a, LocallyOfFiniteType (Z a).ground]
    [∀ a, SmoothOfRelativeDimension d (Y a).ground] [Smooth (P.curve j x).prestable.projection] in
theorem avoid_lifts {a b a' b' : ℕ}
    {v : actualStablePowerPiece G a} {w : actualStablePowerPiece G a'}
    {A : Cut (C₀) a b} {C : Cut (C₀) a' b'}
    (hv : specialization p s hs v.val = A.eqn) (hw : specialization p s hs w.val = C.eqn)
    (ha : 0 < a) (ha' : 2 ≤ a') (X₀ : Triple (C₀))
    (hg : Good A) (hc : Good C) (ht : Evaluation.Geometric A) (hu : Evaluation.Geometric C)
    (hh : Apart A C) (hz : z ∈ (K r)) {i : Fin I} (hi : inFrame G ((t r) ((D r).a z)) i) :
    Avoid v w ((t r) ((D r).a z)) i := by
  by_cases hn : u G v i ((t r) ((D r).a z)) = 0
  · exact Or.inr fun hn' => Set.disjoint_left.mp (Evaluation.support_disjoint hr ha' hh)
      (central_support v A hv ha X₀ hg ht hz hi hn)
      (central_support w C hw (by omega) X₀ hc hu hz hi hn')
  exact Or.inl hn

end FrameGauge
end System
end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
