import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneInsideWindow

/-! Compute the three-field localization on the actual central display. -/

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
-- The localization and both heights must use precisely the same field restrictions.
theorem recorded_display (v q q' : PowerPair G) {a b a₀ b₀ : ℕ} {X₀ : Triple (C₀)}
    (D₀ : Data X₀ a b) (C₁ C₂ : Data X₀ a₀ b₀)
    (hd₀ : Presents hs.self_of_nhds v D₀)
    (hc₁ : Presents hs.self_of_nhds q C₁) (hc₂ : Presents hs.self_of_nhds q' C₂)
    (ha₁ : C₁.Allowed D₀.cubic D₀.quad) (ha₂ : C₂.Allowed D₀.cubic D₀.quad)
    (hD : Evaluation.SimplePair D₀) (hi : S.Isolates (Evaluation.locus D₀))
    {A₀ : Relative.Curvature (U)} (hA₀ : S.Framed R hx he hY hZ m A₀) :
    ∃ B₁ : ℝ, ∀ (g f f' : Relative.Field (U)) (η φ ψ : ℝ → ℝ),
      H.Follows v g η → H.Follows q f φ → H.Follows q' f' ψ →
      Retains η B₁ → Retains φ B₁ → Retains ψ B₁ →
      ∃ (K₁ : Plane.Cover (Fin S.size)) (t₀ s₀ s₁ : Plane.Field K₁),
        let I₀ := K₁.tests.energy (A₀.continuous x)
        (Display.full f A₀ g).potential x = I₀.height s₀.asTest t₀.asTest ∧
        (Display.full f' A₀ g).potential x = I₀.height s₁.asTest t₀.asTest ∧
        Nonempty (I₀.Localization C₁ C₂ D₀.cubic D₀.quad s₀.asTest s₁.asTest t₀.asTest) := by
  obtain ⟨g₁,hg,hv,heq⟩ := Framed.vertical S R hx he hY hZ m hA₀
  obtain ⟨B₁,hB⟩ := H.tracked_localization v q q' D₀ C₁ C₂ hd₀ hc₁ hc₂ ha₁ ha₂ hD hi hg
  refine ⟨B₁,?_⟩
  intro g f f' η φ ψ h₀ hf hf' hη hφ hψ
  let t₀ : Fin 3 → Relative.Field (U) := ![g,f,f']
  have hy₀ := (H.frame_clip v heq h₀).self_of_nhds
  have hy₁ := (H.frame_clip q heq hf).self_of_nhds
  have hy₂ := (H.frame_clip q' heq hf').self_of_nhds
  obtain ⟨Y₀,b₀,hw,hn,hs',he'⟩ := (S.common_height R hx he hY hZ t₀ A₀).self_of_nhds
  have hloc := hB.self_of_nhds hs.self_of_nhds D₀ C₁ C₂ hD hd₀ hc₁ hc₂ ha₁ ha₂
    (b₀ 1) (b₀ 2) (b₀ 0) φ ψ η (fun i => hw i i)
    (by
      intro i
      rw [hw,hs']
      exact hy₁ i)
    (by
      intro i
      rw [hw,hs']
      exact hy₂ i)
    (by
      intro i
      rw [hw,hs']
      exact hy₀ i)
    hφ hψ hη (A₀.vertical x) (hv x)
  obtain ⟨U₀⟩ := hloc
  exact ⟨Y₀,b₀ 0,b₀ 1,b₀ 2,(he' 1 0).trans (Energy.symmetry _ _ _),
    (he' 2 0).trans (Energy.symmetry _ _ _),⟨U₀.localize (A₀.continuous x) hn⟩⟩

end FrameGauge
end System
end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
