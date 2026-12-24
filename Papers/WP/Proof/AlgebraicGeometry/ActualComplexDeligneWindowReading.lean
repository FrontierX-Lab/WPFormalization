import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneCentreReading
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneSpecializedPair

/-! A central height measured in an arbitrary affine presentation of the chosen fibre. -/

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


theorem window_reading (hW : Evaluation.Realizes M W) (hw : x ∈ W.domain)
    [Smooth (cartesianStableFamily base M.p).prestable.projection]
    (F : Projection (stableSystem hr) Q P) :
    ∃ (T : System F (C₀)) (A : Relative.Curvature (U T)) (g f : Relative.Field (U T)),
      T.Framed R hx he hY hZ m A ∧ (U T).Separate g A f ∧
      WideReadings R hx he hY hZ m F (W.solution x hw) (Iso.refl _)
        ((Display.full g A f).potential x) := by
  obtain ⟨T,ht,h,A,g,f,hA,hsep,b,hb⟩ := fitted_display R hx he hY hZ m hW hw F
  refine ⟨T,A,g,f,hA,hsep,b,?_⟩
  intro φ hφ hc hz hr
  obtain ⟨g',f',_,hg,hf,heq⟩ := hb φ hφ hc hz hr
  exact ⟨T,A,hA,Isolates.marked T hw ht,B,inferInstance,M.p,M.open_map,M.point,h,
    inferInstance,main M.seed.terms,other M.seed.terms,g',f',
    FourEquations.window hW hw,hg,hf,heq.self_of_nhds⟩

theorem adapted_reading {W : NormalWindows k₀} (hW : AdaptedWindows W)
    (F : Projection (stableSystem hr) Q P) :
    ∃ (T : System F (C₀)) (A : Relative.Curvature (U T)) (g f : Relative.Field (U T)),
      T.Framed R hx he hY hZ m A ∧ (U T).Separate g A f ∧
      WideReadings R hx he hY hZ m F ((W.patch j x hx).solution x (W.contains j x hx))
        (Iso.refl _) ((Display.full g A f).potential x) := by
  obtain ⟨A,hA,M,hm,hp⟩ := hW j x hx
  let _ := hp inferInstance
  exact window_reading R hx he hY hZ m hm (W.contains j x hx) F

end System
end Fibre
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
