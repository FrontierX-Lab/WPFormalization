import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneUniformTracks
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneWindowTracks

/-! Uniform chart bounds for a fitted pair over the actual relative disk cover. -/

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


open Plane

local notation "C₀" => Pieces.curve P j x
local notation "W₀" i => Relative.Cover.weight (U) i i
local notation "K₀" i => closedBall (0 : ℂ) (Disk.r (Disk.small (S.disk i)))

theorem coefficient_continuous {a : ℕ} (c : actualStablePowerPiece G a)
    (i z) (hz : z ∈ (K₀ i)) : ContinuousAt (H.coefficient c i) (x, z) := by
  have hl := closedBall_subset_closedBall (S.disk i).small_lt.le hz
  exact ((H.scaled_analytic hl c).comp_of_eq ((D i).sheet_near R hx he hY hZ hl).1
    ((D i).sheet_at R hx he hY hZ hl)).continuousAt

omit [IsOpenImmersion p] [∀ a, LocallyOfFiniteType (Z a).ground] in
theorem active_support :
    ∀ᶠ y in 𝓝 x, ∀ i,
      tsupport (restrict y (W₀ i)) ⊆ ball (0 : ℂ) (S.disk i).small.r := by
  have h := S.support_germ R hx he hY hZ
    (P₀ := fun i p => p.2 ∈ ball (0 : ℂ) (S.disk i).small.r)
    (fun _ z hz => (continuous_snd.tendsto (x, z)).eventually (isOpen_ball.eventually_mem hz))
  filter_upwards [h] with y hy i z hz
  exact (hy i z hz).self_of_nhds

theorem shaped_near {a b : ℕ} {A₁ : Cut (C₀) 3 a} {A₂ : Cut (C₀) 2 b}
    {L₁ : Labels S A₁} {L₂ : Labels S A₂} {v : PowerPair G}
    (J₁ : Tracks L₁ x (H.coefficient v.cubic)) (J₂ : Tracks L₂ x (H.coefficient v.quad))
    {g₁ : Fin S.size → Model d × ℂ → ℝ}
    (ha : Apart A₁ A₂)
    (h₁ : S.Isolates (Evaluation.support A₁)) (h₂ : S.Isolates (Evaluation.support A₂))
    (hg : ∀ i, Continuous (g₁ i)) :
    ∃ T : ℝ, 0 < T ∧ ∀ r : ℝ, 0 < r → r < T →
      ∃ b : ℝ, ∀ᶠ y in 𝓝 x, ∀ φ, Retains φ b → ∀ f : Fin S.size → ℂ → ℝ,
        (∀ i, Clipped (restrict y (W₀ i)) (f i) φ
          (raw (g₁ i) (H.coefficient v.cubic i) (H.coefficient v.quad i)) y) →
        Shaped J₁ J₂ y r T (fun i => restrict y (W₀ i)) (fun i => restrict y (g₁ i)) f := by
  exact J₁.uniform J₂ (fun i => (W₀ i)) hg ha (H.coefficient_continuous v.cubic)
    (H.coefficient_continuous v.quad)
    (fun j => S.family_full R hx he hY hZ (L₁.index j) h₁ ((L₁.range _).mpr ⟨j,rfl⟩))
    (fun j => S.family_full R hx he hY hZ (L₂.index j) h₂ ((L₂.range _).mpr ⟨j,rfl⟩))
    active_support

end FrameGauge
end System
end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
