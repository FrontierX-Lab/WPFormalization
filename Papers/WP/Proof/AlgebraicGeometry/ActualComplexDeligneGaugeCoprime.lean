import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneFixedLift

/-! Gauge coefficients in an isolated disk do not vanish off its centre. -/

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

variable {r : Fin S.size} {a b : ℕ} {X₀ : Triple (P.curve j x)}
    (v : PowerPair (cartesianStableFamily (P.family j).family p)) (A : Data X₀ a b)
    (ha : Presents hs.self_of_nhds v A) (hA : Evaluation.SimplePair A)

include ha hA in
theorem scaled_away (hS : S.Isolates (Evaluation.locus A)) (hz : z ∈ (K r)) (hn : z ≠ 0) :
    H.scaled r v.cubic ((D r).a z) ≠ 0 ∧ H.scaled r v.quad ((D r).a z) ≠ 0 := by
  obtain ⟨i, hi⟩ := inFrame.exists_at G ((t r) ((D r).a z))
  rw [Ne, Ne, H.scaled_zero hz hi, H.scaled_zero hz hi]
  constructor
  · intro h
    exact hn (hS r z hz (Or.inl
      (central_support v.cubic A.cubic ha.1 (by decide) X₀ hA.goodC hA.cubic hz hi h)))
  intro h
  exact hn (hS r z hz (Or.inr
    (central_support v.quad A.quad ha.2 (by decide) X₀ hA.goodQ hA.quad hz hi h)))

include ha hA in
theorem scaled_coprime (hz : z ∈ (K r)) :
    H.scaled r v.cubic ((D r).a z) ≠ 0 ∨ H.scaled r v.quad ((D r).a z) ≠ 0 := by
  obtain ⟨i, hi⟩ := inFrame.exists_at G ((t r) ((D r).a z))
  rw [Ne, Ne, H.scaled_zero hz hi, H.scaled_zero hz hi]
  exact avoid_lifts (v := v.cubic) (w := v.quad) ha.1 ha.2 (by decide) (by decide)
    X₀ hA.goodC hA.goodQ hA.cubic hA.quad hA.apart hz hi

end FrameGauge
end System
end Fibre
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
