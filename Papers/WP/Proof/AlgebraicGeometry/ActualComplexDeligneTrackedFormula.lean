import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneTrackedTest

/-! The relative energy formula follows from the tracked numerator and denominator on each fibre. -/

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

set_option maxHeartbeats 1200000 in
-- The two label equivalences and the smooth pair are all indexed by the nearby fibre.
theorem tracked_formula {a b : ℕ} {A₀ : Cut (C₀) 3 a} {E₀ : Cut (C₀) 2 b}
    {L₁ : Labels S A₀} {L₂ : Labels S E₀} {v w : Fin S.size → Model d × ℂ → ℂ}
    (J₁ : Tracks L₁ x v) (J₂ : Tracks L₂ x w) (h₀ : Apart A₀ E₀) (q q' : PowerPair G)
    {a₀ b₀ : ℕ} {X₀ : Triple (C₀)} (C₁ C₂ : Data X₀ a₀ b₀)
    (hc₁ : Presents hs.self_of_nhds q C₁) (hc₂ : Presents hs.self_of_nhds q' C₂)
    (ha₁ : C₁.Allowed A₀ E₀) (ha₂ : C₂.Allowed A₀ E₀)
    {g₁ : Fin S.size → Model d × ℂ → ℝ} (hg : ∀ i, ContDiff ℝ ∞ (g₁ i)) :
    ∃ T B₁ : ℝ, 0 < T ∧ ∀ᶠ y in 𝓝 x, ∀ (h : s y ≫ p = (P j).coordinates.point y)
      {a' b' : ℕ} (A : Cut (P.curve j y) 3 a') (E : Cut (P.curve j y) 2 b'),
      Matches J₁ R hx he hY hZ y A → Matches J₂ R hx he hY hZ y E →
      ∀ {c' d' : ℕ} {X₁ : Triple (P.curve j y)} (C D' : Data X₁ c' d'),
        Presents h q C → Presents h q' D' → C.Allowed A E → D'.Allowed A E →
        ∀ {Y₀ : Plane.Cover (Fin S.size)} (f f' g : Plane.Field Y₀) (φ ψ : ℝ → ℝ),
        (∀ i, Clipped (Y₀.weight i i) (f.val i) φ (raw₀ g₁ q i) y) →
        (∀ i, Clipped (Y₀.weight i i) (f'.val i) ψ (raw₀ g₁ q' i) y) →
        Retains φ B₁ → Retains ψ B₁ →
        ∀ (Ω : Fin S.size → ℂ → ℝ), (∀ i, Ω i = dd (restrict y (g₁ i))) →
        ∀ r t₀ : ℝ, 0 < r → r ≤ T →
        Shaped J₁ J₂ y r t₀ (fun i => Y₀.weight i i) (fun i => restrict y (g₁ i)) g.val →
        Nonempty (SlidingFormula Y₀.tests Ω C D' A E f.asTest f'.asTest g.asTest) := by
  have hg' (i) := (hg i).continuous
  obtain ⟨T₁,b₁,h₁,h₁'⟩ := H.tracked_test J₁ q q' C₁ C₂ hc₁ hc₂
    ha₁.cc ha₁.qc ha₂.cc ha₂.qc hg'
  obtain ⟨T₂,b₂,h₂,h₂'⟩ := H.tracked_test J₂ q q' C₁ C₂ hc₁ hc₂
    ha₁.cq ha₁.qq ha₂.cq ha₂.qq hg'
  refine ⟨min T₁ T₂,max b₁ b₂,lt_min h₁ h₂,?_⟩
  filter_upwards [h₁',h₂'] with y hy hy' h a' b' A E hm hn c' d' X₁ C D' hc hd ha hb
    Y₀ f f' g φ ψ hf hf' hφ hψ Ω hΩ r t₀ hr ht hs'
  obtain ⟨e₁,he₁⟩ := hy h A hm
  obtain ⟨e₂,he₂⟩ := hy' h E hn
  obtain ⟨hc',hj⟩ := he₁ C D' hc hd ha.cc ha.qc hb.cc hb.qc
    (fun i => Y₀.weight i i) f.val f'.val φ ψ hf hf' (hφ.mono (le_max_left _ _))
    (hψ.mono (le_max_left _ _)) r hr (ht.trans (min_le_left _ _))
    (fun j => (hs'.1 j).full)
  obtain ⟨hd',hk⟩ := he₂ C D' hc hd ha.cq ha.qq hb.cq hb.qq
    (fun i => Y₀.weight i i) f.val f'.val φ ψ hf hf' (hφ.mono (le_max_right _ _))
    (hψ.mono (le_max_right _ _)) r hr (ht.trans (min_le_right _ _))
    (fun j => (hs'.2.1 j).full)
  refine Shaped.formula (V := Y₀.tests) hs' h₀ ?_ hΩ e₁ e₂ hc' hd' hj hk
  exact fun i => (hg i).comp (contDiff_const.prodMk contDiff_id)

end FrameGauge
end System
end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
