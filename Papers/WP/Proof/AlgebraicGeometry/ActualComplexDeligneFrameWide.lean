import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneFramePair
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneWideEquations

/-! Simultaneous cutoffs for the original pair on an arbitrary bounded interval. -/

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

theorem wide (B₀ : ℝ) (b : TripleFrame base) (M : High G)
    (a : Seed p b M (s x)) (A : Relative.Curvature (U))
    (hA : ∀ i z, z ∈ (K i) → ∀ v w, coefficients (A.form i) v w (x, z) =
      readMetric m (D i).i (L i) (x, z) v w) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ φ 0 = 0 ∧
      (∀ q : ℝ, ‖q‖ ≤ B₀ → φ =ᶠ[𝓝 q] id) ∧ ∃ f g : Relative.Field (U), (U).Separate f A g ∧
        (∀ i z, z ∈ (K i) → f.val i =ᶠ[𝓝 (x, z)]
          (φ ∘ H.value (main a.terms) i) ∘ (L i)) ∧
        (∀ i z, z ∈ (K i) → g.val i =ᶠ[𝓝 (x, z)]
          (φ ∘ H.value (other a.terms) i) ∘ (L i)) := by
  have hm := H.equations (main a.terms) (fun r z hz i hi =>
    ((D r).seed_distinct R hx p s hs b M a hz hi).first)
  have hn := H.equations (other a.terms) (fun r z hz i hi =>
    ((D r).seed_distinct R hx p s hs b M a hz hi).second)
  exact S.wide_equations R hx he hY hZ m B₀ hm hn (fun r _ hz =>
    H.regular_pair b M a r hz) A hA

end FrameGauge
end System
end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
