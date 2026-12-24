import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneWideRecenter

/-! The intrinsic height after nodal excision with prescribed geometric readings. -/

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

def WideExcised (F : Projection (stableSystem hr) Q P) (E : Passage.Excision F m)
    (hw : x ∈ W.domain) (v : ℝ) : Prop :=
  ∃ (T : System F (C₀)), T.Isolates (windowSites hw) ∧
    ∃ b : ℝ, ∀ η : ℝ → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η → η 0 = 0 → Retains η b →
    ∃ (A : Relative.Curvature (U T)) (g f : Relative.Field (U T)),
      T.Framed R hx he hY hZ m A ∧ (U T).Separate g A f ∧
      ReadsAt R hx he hY hZ m T hw g f η ∧
      v = ∑ i, ∫ z, (E.weight (T.patch i).i ((T.patch i).a z) * T.weight i i z) *
        ((Display.full g A f).slice x).value i z

theorem wide_excised (hw : x ∈ W.domain) (hg : Evaluation.GeometricSolution (C₀) (W.solution x hw))
    (F : Projection (stableSystem hr) Q P) (E : Passage.Excision F m) (hc : E.Clears hw) :
    WideExcised R hx he hY hZ m F E hw (smoothHeight R hx he hY hZ m F hg) := by
  have h₀ := (Evaluation.SimplePair.realized hg).finite
  have h₁ := hg.2.2.1.finite (by decide)
  have h₂ := hg.2.2.2.finite (by decide)
  have hm : (windowSites hw).Finite :=
    (((h₀.union h₁).union h₂).union (Set.finite_range _))
  obtain ⟨T,ht,hs⟩ := exists_separated m E.K hr F (C₀) he hY hZ hm E.closed E.flat hc
  obtain ⟨b,hb⟩ := wide_recenter R hx he hY hZ m hw hg F T ht
  refine ⟨T,ht,b,?_⟩
  intro η hη hk h₀ hr'
  obtain ⟨A,g,f,hA,hsep,hf,hz,heq⟩ := hb η hη hk h₀ hr'
  refine ⟨A,g,f,hA,hsep,hf,?_⟩
  rw [heq,Display.read]
  unfold Slice.height Density.Partition.integral
  apply Finset.sum_congr rfl
  intro i _
  apply integral_congr_ae
  filter_upwards with z
  have hw : ((Display.full g A f).slice x).cover.wt i z = T.weight i i z :=
    T.family_weight R hx he hY hZ i i z
  rw [hw]
  let ρ := fun i z => E.weight (T.patch i).i ((T.patch i).a z)
  by_cases h₀ : T.weight i i z = 0
  · rw [h₀,mul_zero]
  by_cases h₁ : ρ i z = 1
  · rw [show E.weight _ _ = 1 from h₁,one_mul]
  have hz' := ball_subset_closedBall
    (ball_subset_ball (T.disk i).small_lt.le (T.weight_inner i (subset_tsupport _ h₀)))
  rcases hs i with hu|⟨ha,h'⟩
  · exact (h₁ (E.outside _ _ (hu _ hz'))).elim
  have hb := h' _ hz'
  rw [hz i ha z (subset_tsupport _ h₀) hb,mul_zero,mul_zero]

end System
end Fibre
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
