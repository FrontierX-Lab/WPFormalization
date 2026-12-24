import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPDeligneTwin

/-! One common cutoff reads the change of metrics for an actual resolved normal window. -/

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
    {V : Q.Pairs} (m m' : Hermitian.Metric (line V 0))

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
local notation "U" => familyCover S R hx he hY hZ
local notation "At" r => Patch.i (D r)

variable {k₀ : DetFrames P} {x₀ : Model d}
    {M : Symbol.Germ B (k₀ j) (P j).coordinates x₀}
    {W : NormalWindow k₀ j}
    (hW : Evaluation.Realizes M W) (hw : x ∈ W.domain)

include hW hw in
theorem twin_window (h : ∀ᶠ y in 𝓝 x, M.point y ≫ M.p = (P j).coordinates.point y)
    (H : FrameGauge S R hx M.p M.point h he hY hZ m)
    (T : FrameGauge S R hx M.p M.point h he hY hZ m') (hT : T.b = H.b)
    :
    ∀ r z, z ∈ (K r) →
      Twin m m' (At r) (H.value (main M.seed.terms) r) (T.value (main M.seed.terms) r)
        ((L r) (x, z)) ∨
      Twin m m' (At r) (H.value (other M.seed.terms) r) (T.value (other M.seed.terms) r)
        ((L r) (x, z)) := by
  let _ := M.open_map
  let q := W.solution x hw
  have hg := hW.geometric x hw
  obtain ⟨C, hC, hc₁, hc₂, _, hq⟩ := hg.pair
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hW.equations x hw
  exact common_twin H T hT (main M.seed.terms) (other M.seed.terms) q.norm.data C
    ⟨h₁, h₂⟩ ⟨h₃.trans hc₁.symm, h₄.trans hc₂.symm⟩ (Evaluation.SimplePair.realized hg) hC hq

theorem wide_value [Smooth (cartesianStableFamily base M.p).prestable.projection]
    (hS : S.Isolates (Set.range (C₀).prestable.marks))
    (h : ∀ᶠ y in 𝓝 x, M.point y ≫ M.p = (P j).coordinates.point y)
    {A : Relative.Curvature (U)} (ha : S.Framed R hx he hY hZ m A) :
    let _ := M.open_map
    let H := S.isolatedGauge R hx M.p M.point h he hY hZ m hS
    ∃ r : ℝ, ∀ η : ℝ → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η → η 0 = 0 →
      Retains η r → ∃ f g : Relative.Field (U), H.Follows (main M.seed.terms) f η ∧
        H.Follows (other M.seed.terms) g η ∧
        (Display.full f A g).potential x =
          smoothHeight R hx he hY hZ m F (hW.geometric x hw) := by
  let _ := M.open_map
  let H := S.isolatedGauge R hx M.p M.point h he hY hZ m hS
  obtain ⟨r, hr⟩ := smoothHeight_spec R hx he hY hZ m F (hW.geometric x hw)
  refine ⟨r, ?_⟩
  intro η hη hk h₀ ht
  obtain ⟨f, g, hf, hg⟩ := unrestricted_window hW hw h H η hη hk h₀
  refine ⟨f, g, hf, hg, centres_self R hx he hY hZ m ?_ (hr η hη hk h₀ ht)⟩
  exact ⟨S, A, ha, hS, B, inferInstance, M.p, M.open_map, M.point, h,
    inferInstance, main M.seed.terms, other M.seed.terms, f, g,
    FourEquations.window hW hw, hf, hg, rfl⟩

end System
end Fibre
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
