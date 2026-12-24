import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneTrackedLocalization
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneCommonHeight

/-! Compare actual relative display integrals by the prescribed algebraic evaluation. -/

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

def Follows (q : PowerPair G) (f : Relative.Field (U)) (φ : ℝ → ℝ) : Prop :=
  ∀ i z, z ∈ (K i) → f.val i =ᶠ[𝓝 (x, z)] (φ ∘ H.value q i) ∘ (L i)

set_option maxHeartbeats 2200000 in
-- Restrict the three relative fields to the same chart family before comparing energies.
theorem relative_difference (v q q' : PowerPair G) {a b a₀ b₀ : ℕ} {X₀ : Triple (C₀)}
    (D₀ : Data X₀ a b) (C₁ C₂ : Data X₀ a₀ b₀)
    (hd₀ : Presents hs.self_of_nhds v D₀)
    (hc₁ : Presents hs.self_of_nhds q C₁) (hc₂ : Presents hs.self_of_nhds q' C₂)
    (ha₁ : C₁.Allowed D₀.cubic D₀.quad) (ha₂ : C₂.Allowed D₀.cubic D₀.quad)
    (hD : Evaluation.SimplePair D₀) (hi : S.Isolates (Evaluation.locus D₀))
    {A₀ : Relative.Curvature (U)} (hA₀ : S.Framed R hx he hY hZ m A₀) :
    ∃ B₁ : ℝ, ∀ (g f f' : Relative.Field (U)) (η φ ψ : ℝ → ℝ),
      H.Follows v g η → H.Follows q f φ → H.Follows q' f' ψ →
      Retains η B₁ → Retains φ B₁ → Retains ψ B₁ →
      ∀ᶠ y in 𝓝 x, ∀ (h : s y ≫ p = (P j).coordinates.point y)
        {c' d' : ℕ} {X₁ : Triple (P.curve j y)} (A : Data X₁ a b) (C E : Data X₁ c' d'),
        Evaluation.SimplePair A → Presents h v A → Presents h q C → Presents h q' E →
        ∀ (ha : C.Allowed A.cubic A.quad) (hb : E.Allowed A.cubic A.quad),
          (Display.full g A₀ f).potential y - (Display.full g A₀ f').potential y =
            logSq (outgoing ha / outgoing hb) := by
  obtain ⟨g₁,hg,hv,heq⟩ := Framed.vertical S R hx he hY hZ m hA₀
  obtain ⟨B₁,hB⟩ := H.tracked_localization v q q' D₀ C₁ C₂ hd₀ hc₁ hc₂ ha₁ ha₂ hD hi hg
  refine ⟨B₁,?_⟩
  intro g f f' η φ ψ h₀ hf hf' hη hφ hψ
  let t₀ : Fin 3 → Relative.Field (U) := ![g,f,f']
  filter_upwards [hB,H.frame_clip v heq h₀,H.frame_clip q heq hf,H.frame_clip q' heq hf',
    S.common_height R hx he hY hZ t₀ A₀] with y hy hy₀ hy₁ hy₂ ht h c' d' X₁ A C E hA h₁ h₂ h₃ ha hb
  obtain ⟨Y₀,b₀,hw,hn,hs',he'⟩ := ht
  have hloc := hy h A C E hA h₁ h₂ h₃ ha hb (b₀ 1) (b₀ 2) (b₀ 0) φ ψ η
    (fun i => hw i i)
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
    hφ hψ hη (A₀.vertical y) (hv y)
  obtain ⟨U₀⟩ := hloc
  change (Display.full (t₀ 0) A₀ (t₀ 1)).potential y -
    (Display.full (t₀ 0) A₀ (t₀ 2)).potential y = _
  rw [he',he']
  exact U₀.evaluate (A₀.continuous y) hn ha hb

end FrameGauge
end System
end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
