import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneGaugeCoprime
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneQuotientBound

/-! Transfer a bound from the punctured disk to the entire germ of a gauge. -/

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

variable {r : Fin S.size} {a b : ℕ} {X₀ : Triple (P.curve j x)}
    (v : PowerPair (cartesianStableFamily (P.family j).family p)) (A : Data X₀ a b)
    (ha : Presents hs.self_of_nhds v A) (hA : Evaluation.SimplePair A)

include ha hA in
theorem under_of_off (hS : S.Isolates (Evaluation.locus A)) (hz : z ∈ (K r))
    {c d' : ℝ} (hc : c < d')
    (hv : ∀ᶠ w in 𝓝 z, w ∈ (K r) → w ≠ 0 → ‖H.value v r ((D r).a w)‖ < c) :
    S.Under R hx he hY hZ m r (H.value v r) z d' := by
  have hf : ∃ᶠ y in 𝓝 ((D r).a z), H.scaled r v.cubic y ≠ 0 ∧
      H.scaled r v.quad y ≠ 0 ∧ ‖H.value v r y‖ < c := by
    intro h
    have ht := (D r).smooth.continuous.continuousAt.eventually h
    have he : ∀ᶠ w in 𝓝 z, w ∈ (K r) → w = 0 := by
      filter_upwards [ht, hv] with w hw hw' hw₁
      by_contra hn
      obtain ⟨h₁, h₂⟩ := H.scaled_away v A ha hA hS hw₁ hn
      exact hw ⟨h₁, h₂, hw' hw₁ hn⟩
    have he' := he.self_of_nhds hz
    subst z
    have h' : ∀ᶠ w in 𝓝[≠] (0 : ℂ), w = 0 := by
      filter_upwards [he.filter_mono nhdsWithin_le_nhds,
        mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds _ (S.disk r).pos)] with w h₁ h₂
      exact h₁ h₂
    obtain ⟨w, hw, hn⟩ := (h'.and self_mem_nhdsWithin).exists
    exact hn hw
  have hu := quotientLog_bound m ((D r).lands z) (H.scaled_analytic hz v.cubic)
    (H.scaled_analytic hz v.quad) (H.scaled_coprime v A ha hA hz) hf
  rw [Under, (D r).sheet_at R hx he hY hZ hz]
  exact ⟨hu.1, hu.2.trans_lt hc⟩

end FrameGauge
end System
end Fibre
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
