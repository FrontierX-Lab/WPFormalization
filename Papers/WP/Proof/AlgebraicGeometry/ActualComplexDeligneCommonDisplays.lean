import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDelignePrescribedLifts
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneRelatedDisplays

/-! Use one prescribed cutoff for both normalized symbols on their common cover. -/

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

set_option maxHeartbeats 1600000 in
-- Both pairs have dependent lengths in the chosen normalized comparison.
theorem common_displays {a b : ℕ} {c w : ℂ} {X₀ : Triple C} {X₁ : Triple (C₀)}
    {P₀ : Resolved X₀ a b c} {Q₀ : Resolved X₁ a b w} {α : C ≅ (C₀)}
    (B₁ : Normalized.Comparison P₀ Q₀ α) (hB : Evaluation.Aligned B₁)
    (hi : S.Isolates (Evaluation.sites B₁))
    (v q v' q' r : PowerPair G)
    (hv : Presents hs.self_of_nhds v B₁.transported)
    (hq : Presents hs.self_of_nhds q B₁.first)
    (hv' : Presents hs.self_of_nhds v' Q₀.norm.data)
    (hq' : Presents hs.self_of_nhds q' B₁.second)
    (hr' : Presents hs.self_of_nhds r B₁.common)
    {A : Relative.Curvature (U)} (hA : S.Framed R hx he hY hZ m A) :
    ∃ B₂ : ℝ, ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → φ 0 = 0 →
      Retains φ B₂ → ∃ g f g' f' : Relative.Field (U),
      (U).Separate g A f ∧ (U).Separate g' A f' ∧
      H.Follows v g φ ∧ H.Follows q f φ ∧ H.Follows v' g' φ ∧ H.Follows q' f' φ ∧
      Overlap P₀.norm.data Q₀.norm.data α
        ((Display.full g A f).potential x) ((Display.full g' A f').potential x) := by
  obtain ⟨b₁,h₁⟩ := H.prescribed_lifts v q B₁.transported B₁.first hv hq
    hB.transported hB.first B₁.allowed₁ hA
  obtain ⟨b₂,h₂⟩ := H.prescribed_lifts v' q' Q₀.norm.data B₁.second hv' hq'
    hB.target hB.second B₁.allowed₂ hA
  obtain ⟨b₃,h₃⟩ := H.related_displays B₁ hB hi v q v' q' r hv hq hv' hq' hr' hA
  refine ⟨max (max b₁ b₂) b₃,?_⟩
  intro φ hs' hk hz hφ
  obtain ⟨g,f,hL,hg,hf⟩ := h₁ φ hs' hk hz
    (hφ.mono ((le_max_left b₁ b₂).trans (le_max_left _ _)))
  obtain ⟨g',f',hR,hg',hf'⟩ := h₂ φ hs' hk hz
    (hφ.mono ((le_max_right b₁ b₂).trans (le_max_left _ _)))
  have hh := hφ.mono (le_max_right _ _)
  exact ⟨g,f,g',f',hL,hR,hg,hf,hg',hf',h₃ g f g' f' φ φ φ φ hg hf hg' hf' hh hh hh hh⟩

end FrameGauge
end System
end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
