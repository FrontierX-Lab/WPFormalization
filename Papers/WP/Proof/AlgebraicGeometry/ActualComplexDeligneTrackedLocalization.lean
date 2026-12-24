import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneTrackedFormula

/-! The algebraic data and the clipped fields alone determine the localized energy. -/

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

set_option maxHeartbeats 1800000 in
-- Both algebraic and analytic labels vary over this same germ of smooth curves.
theorem tracked_localization (v q q' : PowerPair G) {a b a₀ b₀ : ℕ} {X₀ : Triple (C₀)}
    (D₀ : Data X₀ a b) (C₁ C₂ : Data X₀ a₀ b₀)
    (hd₀ : Presents hs.self_of_nhds v D₀)
    (hc₁ : Presents hs.self_of_nhds q C₁) (hc₂ : Presents hs.self_of_nhds q' C₂)
    (ha₁ : C₁.Allowed D₀.cubic D₀.quad) (ha₂ : C₂.Allowed D₀.cubic D₀.quad)
    (hD : Evaluation.SimplePair D₀) (hi : S.Isolates (Evaluation.locus D₀))
    {g₁ : Fin S.size → Model d × ℂ → ℝ} (hg : ∀ i, ContDiff ℝ ∞ (g₁ i)) :
    ∃ B₁ : ℝ, ∀ᶠ y in 𝓝 x, ∀ (h : s y ≫ p = (P j).coordinates.point y)
      {c' d' : ℕ} {X₁ : Triple (P.curve j y)} (A : Data X₁ a b) (C E : Data X₁ c' d'),
      Evaluation.SimplePair A → Presents h v A → Presents h q C → Presents h q' E →
      C.Allowed A.cubic A.quad → E.Allowed A.cubic A.quad →
      ∀ {Y₀ : Plane.Cover (Fin S.size)} (f f' g : Plane.Field Y₀) (φ ψ η : ℝ → ℝ),
      (∀ i, Y₀.weight i i = restrict y (W₀ i)) →
      (∀ i, Clipped (Y₀.weight i i) (f.val i) φ (raw₀ g₁ q i) y) →
      (∀ i, Clipped (Y₀.weight i i) (f'.val i) ψ (raw₀ g₁ q' i) y) →
      (∀ i, Clipped (Y₀.weight i i) (g.val i) η (raw₀ g₁ v i) y) →
      Retains φ B₁ → Retains ψ B₁ → Retains η B₁ →
      ∀ (Ω : Fin S.size → ℂ → ℝ), (∀ i, Ω i = dd (restrict y (g₁ i))) →
      Nonempty (SlidingFormula Y₀.tests Ω C E A.cubic A.quad f.asTest f'.asTest g.asTest) := by
  have h₁ : S.Isolates (Evaluation.support D₀.cubic) :=
    fun i z hz ht => hi i z hz (Or.inl ht)
  have h₂ : S.Isolates (Evaluation.support D₀.quad) :=
    fun i z hz ht => hi i z hz (Or.inr ht)
  obtain ⟨L₁,⟨J₁⟩⟩ := H.all_roots v.cubic D₀.cubic hd₀.1 (by decide) X₀ hD.goodC hD.cubic h₁
  obtain ⟨L₂,⟨J₂⟩⟩ := H.all_roots v.quad D₀.quad hd₀.2 (by decide) X₀ hD.goodQ hD.quad h₂
  obtain ⟨T,hT,ht⟩ := H.shaped_near (v := v) J₁ J₂ hD.apart h₁ h₂ (fun i => (hg i).continuous)
  obtain ⟨T',b₁,hT',ht'⟩ := H.tracked_formula J₁ J₂ hD.apart q q' C₁ C₂ hc₁ hc₂ ha₁ ha₂ hg
  let r := min (T / 2) T'
  have hr : 0 < r := lt_min (half_pos hT) hT'
  have hr' : r < T := (min_le_left _ _).trans_lt (half_lt_self hT)
  obtain ⟨b₂,hb₂⟩ := ht r hr hr'
  refine ⟨max b₁ b₂,?_⟩
  filter_upwards [ht',hb₂,H.match_roots v.cubic J₁ (by decide),
    H.match_roots v.quad J₂ (by decide)]
    with y hy hz hm hn h c' d' X₁ A C E hA h₀ hc he' ha hb Y₀ f f' g φ ψ η hw hf hf' hg'
      hφ hψ hη Ω hΩ
  have hj := hm h _ rfl h₀.1 X₁ hA.goodC hA.cubic
  have hk := hn h _ rfl h₀.2 X₁ hA.goodQ hA.quad
  refine hy h _ _ hj hk C E hc he' ha hb f f' g φ ψ hf hf'
    (hφ.mono (le_max_left _ _)) (hψ.mono (le_max_left _ _)) Ω hΩ r T hr (min_le_right _ _) ?_
  rw [show (fun i => Y₀.weight i i) = (fun i => restrict y (W₀ i)) from funext hw]
  refine hz η (hη.mono (le_max_right _ _)) g.val ?_
  intro i
  rw [← hw]
  exact hg' i

end FrameGauge
end System
end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
