import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneSeparatedCover

/-! Outside a prescribed flat region the disks alone determine the canonical norm. -/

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

theorem outside_norm {V₀ : NormalWindows k₀} (h : Evaluation.GeometricWindows V₀)
    (hw : x ∈ W.domain) (hg : Evaluation.GeometricSolution (C₀) (W.solution x hw))
    (F : Projection (stableSystem hr) Q P) (K : Index Z → Set (Model e))
    (ho : ∀ i, IsClosed (K i))
    (hf : ∀ i y, y ∈ (Q i).coordinates.domain → y ∈ K i → ∀ᶠ w in 𝓝 y, F.FibreFlat m i w)
    (ha : ∀ D : Patch F (C₀), D.disk.point 0 ∈ windowSites hw → D.a 0 ∉ K D.i) :
    ∃ (T : System F (C₀)) (A : Relative.Curvature (U T)) (g f : Relative.Field (U T)),
      T.Isolates (windowSites hw) ∧ T.Framed R hx he hY hZ m A ∧ (U T).Separate g A f ∧
      ∀ ρ : Index Z → Model e → ℝ, (∀ i y, y ∉ K i → ρ i y = 1) →
        smoothNorm R hx he hY hZ m F h =
          Real.exp (∑ i, ∫ z, (ρ (T.patch i).i ((T.patch i).a z) * T.weight i i z) *
            ((Display.full g A f).slice x).value i z) / Complex.normSq (W.coeff x) := by
  have h₀ := (Evaluation.SimplePair.realized hg).finite
  have h₁ := hg.2.2.1.finite (by decide)
  have h₂ := hg.2.2.2.finite (by decide)
  have hm : (windowSites hw).Finite :=
    (((h₀.union h₁).union h₂).union (Set.finite_range _))
  obtain ⟨T,ht,hs⟩ := exists_separated m K hr F (C₀) he hY hZ hm ho hf ha
  obtain ⟨A,g,f,hA,hsep,heq⟩ := cut_norm R hx he hY hZ m h hw hg F T ht
  refine ⟨T,A,g,f,ht,hA,hsep,?_⟩
  intro ρ hρ
  apply heq (fun i z => ρ (T.patch i).i ((T.patch i).a z))
  intro i z hz hn
  have hz' := ball_subset_closedBall
    (ball_subset_ball (T.disk i).small_lt.le (T.weight_inner i (subset_tsupport _ hz)))
  rcases hs i with hk|⟨hi,hk⟩
  · exact (hn (hρ _ _ (hk _ hz'))).elim
  exact ⟨hi,hk _ hz'⟩

end System
end Fibre
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
