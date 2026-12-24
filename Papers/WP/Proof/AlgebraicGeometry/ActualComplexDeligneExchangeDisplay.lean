import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneRecordedDisplay

/-! Changing the auxiliary display changes precisely the incoming normalizing term. -/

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

theorem exchange_display (v q q' : PowerPair G) {a b a₀ b₀ : ℕ} {X₀ : Triple (C₀)}
    (D₀ : Data X₀ a b) (C₁ C₂ : Data X₀ a₀ b₀)
    (hd₀ : Presents hs.self_of_nhds v D₀)
    (hc₁ : Presents hs.self_of_nhds q C₁) (hc₂ : Presents hs.self_of_nhds q' C₂)
    (ha₁ : D₀.Allowed C₁.cubic C₁.quad) (ha₂ : D₀.Allowed C₂.cubic C₂.quad)
    (hD : Evaluation.SimplePair D₀) (h₁ : Evaluation.SimplePair C₁)
    (h₂ : Evaluation.SimplePair C₂) (hi : S.Isolates (Evaluation.locus D₀))
    {A₀ : Relative.Curvature (U)} (hA₀ : S.Framed R hx he hY hZ m A₀) :
    ∃ B₁ : ℝ, ∀ (g f f' : Relative.Field (U)) (η φ ψ : ℝ → ℝ),
      H.Follows v g η → H.Follows q f φ → H.Follows q' f' ψ →
      Retains η B₁ → Retains φ B₁ → Retains ψ B₁ →
      (Display.full g A₀ f).potential x - logSq (incoming ha₁) =
        (Display.full g A₀ f').potential x - logSq (incoming ha₂) := by
  obtain ⟨B₁,hB⟩ := H.recorded_display v q q' D₀ C₁ C₂ hd₀ hc₁ hc₂
    (h₁.reverse_allowed ha₁) (h₂.reverse_allowed ha₂) hD hi hA₀
  refine ⟨B₁,?_⟩
  intro g f f' η φ ψ hg hf hf' hη hφ hψ
  obtain ⟨K₁,t₀,s₀,s₁,hL,hR,⟨hloc⟩⟩ := hB g f f' η φ ψ hg hf hf' hη hφ hψ
  rw [(S.display_symmetry R hx he hY hZ g f A₀).self_of_nhds,
    (S.display_symmetry R hx he hY hZ g f' A₀).self_of_nhds,hL,hR,
    Energy.symmetry _ s₀.asTest t₀.asTest,Energy.symmetry _ s₁.asTest t₀.asTest]
  exact Energy.auxiliary hloc ha₁ ha₂ h₁.goodC h₁.goodQ h₂.goodC h₂.goodQ

end FrameGauge
end System
end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
