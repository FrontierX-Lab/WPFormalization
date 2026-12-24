import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneFixedLift

/-! Express the weighted integral by the original atlas weight on the central slice. -/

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
open Deligne Deligne.Symbol Moving Moving.FibreIntegral Moving.FibreIntegral.Relative
open Relative.Density Plane FrameGauge

local notation "C₀" => Pieces.curve P j x
local notation "U" T => familyCover T R hx he hY hZ

variable {k₀ : DetFrames P} {x₀ : Model d}
    {M : Symbol.Germ B (k₀ j) (P j).coordinates x₀}
    {W : NormalWindow k₀ j}


open MeasureTheory

def WeightedReading (F : Projection (stableSystem hr) Q P) (E : Passage.Excision F m)
    (hw : x ∈ W.domain) (φ : ℝ → ℝ) (v : ℝ) : Prop :=
  ∃ (T : System F (C₀)) (A : Relative.Curvature (U T)) (g f : Relative.Field (U T)),
    T.Isolates (windowSites hw) ∧ T.Framed R hx he hY hZ m A ∧
    ReadsAt R hx he hY hZ m T hw g f φ ∧
    v = ∑ i, ∫ z, (E.weight (T.patch i).i ((T.patch i).a z) * T.weight i i z) *
      ((Display.full g A f).slice x).value i z

theorem weighted_at (T : System F (C₀)) (E : Passage.Excision F m) (w : Relative.Field (U T))
    (hw : ∀ i z, z ∈ closedBall (0 : ℂ) (T.disk i).r →
      w.val i =ᶠ[𝓝 (x, z)] E.weight (T.patch i).i ∘ (T.patch i).sheet R hx he hY hZ)
    (g f : Relative.Field (U T)) (A : Relative.Curvature (U T)) :
    T.weighted R hx he hY hZ w g A f =
      ∑ i, ∫ z, (E.weight (T.patch i).i ((T.patch i).a z) * T.weight i i z) *
        ((Display.full g A f).slice x).value i z := by
  unfold weighted
  apply Finset.sum_congr rfl
  intro i _
  apply integral_congr_ae
  filter_upwards with z
  rw [show (U T).weight i i (x,z) = T.weight i i z from T.family_weight R hx he hY hZ i i z]
  by_cases hz : T.weight i i z = 0
  · rw [hz,mul_zero,mul_zero]
  have hk := ball_subset_closedBall
    (ball_subset_ball (T.disk i).small_lt.le (T.weight_inner i (subset_tsupport _ hz)))
  rw [(hw i z hk).self_of_nhds,Function.comp_apply,(T.patch i).sheet_at R hx he hY hZ hk]

end System
end Fibre
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
