import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDelignePrescribedWindow

/-! Each point of the chosen normalized window has a smooth geometric fibre. -/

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

variable {k₀ : DetFrames P} {x₀ : Model d}
    {M : Symbol.Germ B (k₀ j) (P j).coordinates x₀}
    {W : NormalWindow k₀ j}

omit [Smooth (P.curve j x).prestable.projection] in
theorem smooth_in_window (hW : Evaluation.Realizes M W)
    (h : Smooth (cartesianStableFamily base M.p).prestable.projection)
    (hw : x ∈ W.domain) : Smooth (P.curve j x).prestable.projection := by
  let a := (Tail.stage base M.p (M.point x) ((P j).coordinates.point x) (hW.projects x hw)).inv
  rw [← a.hom_over]
  change Smooth (a.iso.hom ≫ pullback.snd
    (cartesianStableFamily base M.p).prestable.projection (M.point x))
  infer_instance

include hx in
theorem smooth_window (b₀ : DetFrames P) (hr : 2 < 2 * g + n) :
    ∃ (W : NormalWindow b₀ j) (B : Type) (_ : CommRing B)
      (M : Symbol.Germ B (b₀ j) (P j).coordinates x),
      x ∈ W.domain ∧ Evaluation.Realizes M W ∧
      Smooth (cartesianStableFamily base M.p).prestable.projection ∧
      ∀ y ∈ W.domain, Smooth (P.curve j y).prestable.projection := by
  obtain ⟨B,hB,M,hm⟩ := smooth_germ hx (b₀ j) hr
  obtain ⟨W,hw,hW⟩ := Evaluation.window_at M hr hx
  exact ⟨W,B,hB,M,hw,hW,hm,fun y hy => smooth_in_window hW hm hy⟩

end System

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
