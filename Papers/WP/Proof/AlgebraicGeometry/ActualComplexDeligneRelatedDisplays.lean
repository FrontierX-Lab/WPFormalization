import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneExchangeDisplay

/-! Construct a common auxiliary field and compare the normalized displays on an isolated system. -/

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

set_option maxHeartbeats 2000000 in
-- The comparison passes through a single auxiliary field on the target curve.
theorem related_displays {a b : ℕ} {c w : ℂ} {X₀ : Triple C} {X₁ : Triple (C₀)}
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
    ∃ B₂ : ℝ, ∀ (g f g' f' : Relative.Field (U)) (η φ η' φ' : ℝ → ℝ),
      H.Follows v g η → H.Follows q f φ → H.Follows v' g' η' → H.Follows q' f' φ' →
      Retains η B₂ → Retains φ B₂ → Retains η' B₂ → Retains φ' B₂ →
      Overlap P₀.norm.data Q₀.norm.data α
        ((Display.full g A f).potential x) ((Display.full g' A f').potential x) := by
  have hl : B₁.transported.Allowed B₁.common.cubic B₁.common.quad := by
    rw [B₁.commonD,B₁.commonE]
    exact B₁.h.src
  have ht : Q₀.norm.data.Allowed B₁.common.cubic B₁.common.quad := by
    rw [B₁.commonD,B₁.commonE]
    exact B₁.h.tgt
  have h₁ : S.Isolates (Evaluation.locus B₁.transported) :=
    fun i z hz hu => hi i z hz (Or.inl (Or.inr hu))
  have h₂ : S.Isolates (Evaluation.locus Q₀.norm.data) :=
    fun i z hz hu => hi i z hz (Or.inr hu)
  have h₃ : S.Isolates (Evaluation.locus B₁.common) :=
    fun i z hz hu => hi i z hz (Or.inl (Or.inl (Or.inr hu)))
  obtain ⟨b₁,h₄⟩ := H.exchange_display v q r B₁.transported B₁.first B₁.common
    hv hq hr' B₁.allowed₁ hl hB.transported hB.first hB.common h₁ hA
  obtain ⟨b₂,h₅⟩ := H.exchange_display v' q' r Q₀.norm.data B₁.second B₁.common
    hv' hq' hr' B₁.allowed₂ ht hB.target hB.second hB.common h₂ hA
  obtain ⟨b₃,h₆⟩ := H.recorded_display r v v' B₁.common B₁.transported Q₀.norm.data
    hr' hv hv' hl ht hB.common h₃ hA
  let B₂ := max (max b₁ b₂) b₃
  obtain ⟨ψ,_,z,hψ,_,_,hz⟩ := H.lifted_pair v r B₁.transported B₁.common hv hr'
    hB.transported hB.common hl hA B₂
  refine ⟨B₂,?_⟩
  intro g f g' f' η φ η' φ' hg hf hg' hf' hη hφ hη' hφ'
  have he₁ : b₁ ≤ B₂ := (le_max_left _ _).trans (le_max_left _ _)
  have he₂ : b₂ ≤ B₂ := (le_max_right _ _).trans (le_max_left _ _)
  have he₃ : b₃ ≤ B₂ := le_max_right _ _
  have ha := h₄ g f z η φ ψ hg hf hz (hη.mono he₁) (hφ.mono he₁) (hψ.mono he₁)
  have hb := h₅ g' f' z η' φ' ψ hg' hf' hz (hη'.mono he₂) (hφ'.mono he₂) (hψ.mono he₂)
  obtain ⟨K₁,t₀,s₀,s₁,hL,hR,⟨hT⟩⟩ :=
    h₆ z g g' ψ η η' hz hg hg' (hψ.mono he₃) (hη.mono he₃) (hη'.mono he₃)
  rw [B₁.one₁,logSq,Units.val_one,map_one,Real.log_one,sub_zero,hL] at ha
  rw [B₁.one₂,logSq,Units.val_one,map_one,Real.log_one,sub_zero,hR] at hb
  rw [ha,hb]
  simp only [B₁.commonD,B₁.commonE] at hT ⊢
  exact Overlap.common _ B₁.h _ _ _ hT

end FrameGauge
end System
end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
