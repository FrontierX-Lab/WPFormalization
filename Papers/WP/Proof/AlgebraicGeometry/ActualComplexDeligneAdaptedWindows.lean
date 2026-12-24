import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneCanonicalDisplay

/-! Choose geometric windows simultaneously, staying on the smooth locus at smooth centres. -/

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

open Deligne Deligne.Symbol Moving
local notation "base" => StableMarkedFamilyOver.family (P.family j)
local notation "C₀" => Pieces.curve P j x


variable {b₀ : DetFrames P}

def AdaptedWindows (W : NormalWindows b₀) : Prop :=
  ∀ i y hy, ∃ (A : Type) (_ : CommRing A)
    (M : Symbol.Germ A (b₀ i) (P i).coordinates y),
    Evaluation.Realizes M (W.patch i y hy) ∧
    (Smooth (P.curve i y).prestable.projection →
      Smooth (cartesianStableFamily (P.family i).family M.p).prestable.projection)

theorem adapted_windows (b₀ : DetFrames P) (hr : 2 < 2 * g + n) :
    ∃ W : NormalWindows b₀, AdaptedWindows W := by
  obtain ⟨V,hV⟩ := Evaluation.geometric_windows b₀ hr
  have h (i : Index Y) (y : Model d) (hy : y ∈ (P i).coordinates.domain) :
      ∃ U : NormalWindow b₀ i, y ∈ U.domain ∧
      ∃ (A : Type) (_ : CommRing A) (M : Symbol.Germ A (b₀ i) (P i).coordinates y),
        Evaluation.Realizes M U ∧
        (Smooth (P.curve i y).prestable.projection →
          Smooth (cartesianStableFamily (P.family i).family M.p).prestable.projection) := by
    by_cases hs : Smooth (P.curve i y).prestable.projection
    · obtain ⟨U,A,hA,M,hu,hm,hp,_⟩ := smooth_window hy b₀ hr
      exact ⟨U,hu,A,hA,M,hm,fun _ => hp⟩
    obtain ⟨A,hA,M,hm⟩ := hV i y hy
    exact ⟨V.patch i y hy,V.contains i y hy,A,hA,M,hm,fun h => (hs h).elim⟩
  choose f hf using h
  exact ⟨⟨f, fun i y hy => (hf i y hy).1⟩,fun i y hy => (hf i y hy).2⟩

theorem AdaptedWindows.geometric {W : NormalWindows b₀} (h : AdaptedWindows W) :
    Evaluation.GeometricWindows W := by
  intro i y hy
  obtain ⟨A,hA,M,hm,_⟩ := h i y hy
  exact ⟨A,hA,M,hm⟩

end System
end Fibre
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
