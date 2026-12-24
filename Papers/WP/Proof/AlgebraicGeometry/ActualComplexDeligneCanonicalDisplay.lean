import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneSmoothWindow

/-! On each smooth normal window one can use the distinguished gauge on a marked cover. -/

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


open Deligne Deligne.Symbol Moving Moving.FibreIntegral Moving.FibreIntegral.Relative
open Relative.Density Plane FrameGauge

local notation "C₀" => Pieces.curve P j x
local notation "U" T => familyCover T R hx he hY hZ

variable {k₀ : DetFrames P} {x₀ : Model d}
    {M : Symbol.Germ B (k₀ j) (P j).coordinates x₀}
    {W : NormalWindow k₀ j}

set_option maxHeartbeats 1600000 in
-- The gauge fields and moving pairs use the same dependent family on every patch.
theorem fitted_display (hW : Evaluation.Realizes M W) (hw : x ∈ W.domain)
    [Smooth (cartesianStableFamily base M.p).prestable.projection]
    (F : Projection (stableSystem hr) Q P) :
    ∃ (T : System F (C₀)) (ht : T.Isolates (windowSites hw))
      (h : ∀ᶠ y in 𝓝 x, M.point y ≫ M.p = (P j).coordinates.point y)
      (A : Relative.Curvature (U T)) (g f : Relative.Field (U T)),
      letI := M.open_map
      let J := T.isolatedGauge R hx M.p M.point h he hY hZ m (Isolates.marked T hw ht)
      T.Framed R hx he hY hZ m A ∧ (U T).Separate g A f ∧
      ∃ b : ℝ, ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → φ 0 = 0 →
        Retains φ b → ∃ g' f' : Relative.Field (U T),
        (U T).Separate g' A f' ∧ J.Follows (main M.seed.terms) g' φ ∧
        J.Follows (other M.seed.terms) f' φ ∧
        (Display.full g A f).potential =ᶠ[𝓝 x] (Display.full g' A f').potential := by
  let _ := M.open_map
  have h : ∀ᶠ y in 𝓝 x, M.point y ≫ M.p = (P j).coordinates.point y :=
    (W.isOpen.eventually_mem hw).mono (fun y hy => hW.projects y hy)
  obtain ⟨T,ht⟩ := exists_window_system he hY hZ hw F (hW.geometric x hw)
  let J := T.isolatedGauge R hx M.p M.point h he hY hZ m (Isolates.marked T hw ht)
  obtain ⟨A,hA⟩ := T.nearby_curvature R hx he hY hZ m
  obtain ⟨g,f,hsep,hb⟩ := prescribed_window hW hw h J ht hA
  exact ⟨T,ht,h,A,g,f,hA,hsep,hb⟩

end System

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
