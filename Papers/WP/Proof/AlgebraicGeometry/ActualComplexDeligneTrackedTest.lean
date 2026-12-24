import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneClearTracks

/-! A single lower bound for the cutoff gives every center value and inner harmonic germ. -/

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

theorem tracked_test {a b : ℕ} {A₀ : Cut (C₀) a b} {L₁ : Labels S A₀}
    {v : Fin S.size → Model d × ℂ → ℂ} (J : Tracks L₁ x v) (q q' : PowerPair G)
    {a₀ b₀ : ℕ} {X₀ : Triple (C₀)} (C₁ C₂ : Data X₀ a₀ b₀)
    (hc₁ : Presents hs.self_of_nhds q C₁) (hc₂ : Presents hs.self_of_nhds q' C₂)
    (ha₁ : Apart C₁.cubic A₀) (hb₁ : Apart C₁.quad A₀)
    (ha₂ : Apart C₂.cubic A₀) (hb₂ : Apart C₂.quad A₀)
    {g₁ : Fin S.size → Model d × ℂ → ℝ} (hg : ∀ i, Continuous (g₁ i)) :
    ∃ T B₁ : ℝ, 0 < T ∧ ∀ᶠ y in 𝓝 x, ∀ (h : s y ≫ p = (P j).coordinates.point y)
      {b' : ℕ} (A : Cut (P.curve j y) a b'), Matches J R hx he hY hZ y A →
      ∃ e₀ : Fin b' ≃ Fin b, ∀ {a' c' : ℕ} {X₀ : Triple (P.curve j y)}
        (C E : Data X₀ a' c'), Presents h q C → Presents h q' E →
        Apart C.cubic A → Apart C.quad A → Apart E.cubic A → Apart E.quad A →
        ∀ (w f f' : Fin S.size → ℂ → ℝ) (φ ψ : ℝ → ℝ),
        (∀ i, Clipped (w i) (f i) φ (raw₀ g₁ q i) y) →
        (∀ i, Clipped (w i) (f' i) ψ (raw₀ g₁ q' i) y) →
        Retains φ B₁ → Retains ψ B₁ → ∀ r : ℝ, 0 < r → r ≤ T →
        (∀ l, ∀ z ∈ closedBall (J.root l y) r, w (L₁.index l) =ᶠ[𝓝 z] 1) →
        (∀ i, AtValue ((f - f') (L₁.index (e₀ i))) (J.root (e₀ i) y) (relative C E A i)) ∧
        ∀ l, ∀ z ∈ closedBall (J.root l y) r, HarmonicAt ((f - f') (L₁.index l)) z := by
  obtain ⟨T₁,b₁,h₁,h₁'⟩ := H.clear_tracks J q C₁ hc₁ ha₁ hb₁ hg
  obtain ⟨T₂,b₂,h₂,h₂'⟩ := H.clear_tracks J q' C₂ hc₂ ha₂ hb₂ hg
  refine ⟨min T₁ T₂,max b₁ b₂,lt_min h₁ h₂,?_⟩
  filter_upwards [H.match_germs J q q' hg,h₁',h₂'] with y hy hh hk h b' A hm
  obtain ⟨e₀,he'⟩ := hy h A hm
  refine ⟨e₀,?_⟩
  intro a' c' X₀ C E hc hd ha hb h₅ h₆ w f f' φ ψ hf hf' hφ hψ r hr ht hw
  have hn (i z) (hz : z ∈ closedBall (J.root i y) r) : z ∈ tsupport (w (L₁.index i)) := by
    apply subset_closure
    rw [Function.mem_support,show w (L₁.index i) z = 1 from (hw i z hz).self_of_nhds]
    exact one_ne_zero
  have hφ' := hφ.mono (le_max_left b₁ b₂)
  have hψ' := hψ.mono (le_max_right b₁ b₂)
  constructor
  · exact he' C E hc hd ha hb h₅ h₆ w f f' φ ψ hf hf'
      (fun l => hn l _ (mem_closedBall_self hr.le))
      (fun l => hφ' _ (hh l _ (mem_closedBall_self h₁.le)).2.2.2.2)
      (fun l => hψ' _ (hk l _ (mem_closedBall_self h₂.le)).2.2.2.2)
  intro i z hz
  exact ((hh i).read (hg _) (hf _) hφ'
    (closedBall_subset_closedBall (ht.trans (min_le_left _ _)) hz) (hn i z hz)).difference
      ((hk i).read (hg _) (hf' _) hψ'
        (closedBall_subset_closedBall (ht.trans (min_le_right _ _)) hz) (hn i z hz))

end FrameGauge
end System
end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
