import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneDisplaySymmetry

/-! A pair of sections determines the same nearby energy for all sufficiently wide clips. -/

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

set_option maxHeartbeats 1800000 in
-- Use the same relative curvature for both changes, one in each argument.
theorem stable_pair (v q : PowerPair G) {a b c d' : ℕ} {X₀ : Triple (C₀)}
    (D₀ : Data X₀ a b) (C₁ : Data X₀ c d')
    (hd₀ : Presents hs.self_of_nhds v D₀) (hc₁ : Presents hs.self_of_nhds q C₁)
    (ha₁ : D₀.Allowed C₁.cubic C₁.quad)
    (hD : Evaluation.SimplePair D₀) (hC : Evaluation.SimplePair C₁)
    (hi : S.Isolates (Evaluation.locus D₀)) (hj : S.Isolates (Evaluation.locus C₁))
    {A₀ : Relative.Curvature (U)} (hA₀ : S.Framed R hx he hY hZ m A₀) :
    ∃ B₁ : ℝ, ∀ (g f g' f' : Relative.Field (U)) (η φ η' φ' : ℝ → ℝ),
      H.Follows v g η → H.Follows q f φ → H.Follows v g' η' → H.Follows q f' φ' →
      Retains η B₁ → Retains φ B₁ → Retains η' B₁ → Retains φ' B₁ →
      ∀ᶠ y in 𝓝 x, ∀ (h : s y ≫ p = (P j).coordinates.point y)
        {X₁ : Triple (P.curve j y)} (A : Data X₁ a b) (C : Data X₁ c d'),
        Evaluation.SimplePair A → Evaluation.SimplePair C → Presents h v A → Presents h q C →
        A.Allowed C.cubic C.quad →
        (Display.full g A₀ f).potential y = (Display.full g' A₀ f').potential y := by
  have ha₂ := hC.reverse_allowed ha₁
  obtain ⟨b₁,h₁⟩ := H.relative_difference v q q D₀ C₁ C₁ hd₀ hc₁ hc₁ ha₂ ha₂ hD hi hA₀
  obtain ⟨b₂,h₂⟩ := H.relative_difference q v v C₁ D₀ D₀ hc₁ hd₀ hd₀ ha₁ ha₁ hC hj hA₀
  refine ⟨max b₁ b₂,?_⟩
  intro g f g' f' η φ η' φ' hg hf hg' hf' hη hφ hη' hφ'
  have hL := le_max_left b₁ b₂
  have hR := le_max_right b₁ b₂
  filter_upwards [h₁ g f f' η φ φ' hg hf hf' (hη.mono hL) (hφ.mono hL) (hφ'.mono hL),
    h₂ f' g g' φ' η η' hf' hg hg' (hφ'.mono hR) (hη.mono hR) (hη'.mono hR),
    S.display_symmetry R hx he hY hZ g f' A₀,S.display_symmetry R hx he hY hZ g' f' A₀]
    with y hy hy' hu hv h X₁ A C hA hC' ha hc hb
  have hb' := hC'.reverse_allowed hb
  have ht := hy h A C C hA ha hc hc hb' hb'
  have ht' := hy' h C A A hC' hc ha ha hb hb
  rw [logSq_div,sub_self,sub_eq_zero] at ht ht'
  exact ht.trans (hu.trans (ht'.trans hv.symm))

end FrameGauge
end System
end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
