import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneCommonDisplays
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneLiftPair

/-! Construct normalized overlap fields on the central fibre without any prescribed lifts. -/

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

local notation "sp" => Filter.Eventually.self_of_nhds hs

omit [IsOpenImmersion p] [∀ a, LocallyOfFiniteType (Z a).ground]
    [∀ a, SmoothOfRelativeDimension d (Y a).ground] [Smooth (P.curve j x).prestable.projection] in
theorem pair_at (B₁ : TripleFrame base) {a b : ℕ} {X₀ : Triple (C₀)}
    (A : Data X₀ a b) (hx : x ∈ (P j).coordinates.domain) :
    ∃ v : PowerPair G, Presents hs.self_of_nhds v A := by
  have hz : s x ≫ p ≫ (P.family j).ground = 𝟙 _ := by
    rw [← Category.assoc,hs.self_of_nhds]
    exact (P j).coordinates.ground_eq hx
  exact lift_pair base p (s x) hs.self_of_nhds B₁ (point_surj (s x) _ hz) A

set_option maxHeartbeats 1400000 in
-- The target pair, transported pair and common auxiliary pair can all be lifted independently.
theorem comparison_fields {a b : ℕ} {c w : ℂ} {X₀ : Triple C} {X₁ : Triple (C₀)}
    {P₀ : Resolved X₀ a b c} {Q₀ : Resolved X₁ a b w} {α : C ≅ (C₀)}
    (B₁ : Normalized.Comparison P₀ Q₀ α) (hB : Evaluation.Aligned B₁)
    (hi : S.Isolates (Evaluation.sites B₁)) (b₀ : TripleFrame base)
    {A : Relative.Curvature (U)} (hA : S.Framed R hx he hY hZ m A) :
    ∃ (v q v' q' : PowerPair G),
      Presents hs.self_of_nhds v B₁.transported ∧ Presents hs.self_of_nhds q B₁.first ∧
      Presents hs.self_of_nhds v' Q₀.norm.data ∧ Presents hs.self_of_nhds q' B₁.second ∧
    ∃ B₂ : ℝ, ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → φ 0 = 0 →
      Retains φ B₂ → ∃ g f g' f' : Relative.Field (U),
      (U).Separate g A f ∧ (U).Separate g' A f' ∧
      H.Follows v g φ ∧ H.Follows q f φ ∧ H.Follows v' g' φ ∧ H.Follows q' f' φ ∧
      Overlap P₀.norm.data Q₀.norm.data α
        ((Display.full g A f).potential x) ((Display.full g' A f').potential x) := by
  obtain ⟨v,hv⟩ := pair_at (hs := hs) b₀ B₁.transported hx
  obtain ⟨q,hq⟩ := pair_at (hs := hs) b₀ B₁.first hx
  obtain ⟨v',hv'⟩ := pair_at (hs := hs) b₀ Q₀.norm.data hx
  obtain ⟨q',hq'⟩ := pair_at (hs := hs) b₀ B₁.second hx
  obtain ⟨r,hr'⟩ := pair_at (hs := hs) b₀ B₁.common hx
  exact ⟨v,q,v',q',hv,hq,hv',hq',
    H.common_displays B₁ hB hi v q v' q' r hv hq hv' hq' hr' hA⟩

end FrameGauge
end System
end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
