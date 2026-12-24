import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneFittedCounts
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneFrameLogEquation

/-! The same unit gives both equations of each fitted window along a central disk. -/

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


open Deligne Deligne.Symbol Moving
variable {r : Fin S.size}

local notation "C₀" => Pieces.curve P j x
local notation "T" => System.disk S r

variable {k₀ : DetFrames P} {x₀ : Model d}
    {M : Symbol.Germ B (k₀ j) (P j).coordinates x₀}
    {W : NormalWindow k₀ j} (hW : Evaluation.Realizes M W) (hw : x ∈ W.domain)

include hW hw in
theorem fitted_log
    (h : ∀ᶠ y in 𝓝 x, M.point y ≫ M.p = (P j).coordinates.point y)
    (J : FrameGauge S R hx M.p M.point h he hY hZ m)
    (hz : z ∈ ball (0 : ℂ) (S.disk r).r)
    {l : Fin (actualStableLogarithmicFiniteFrames_arbitraryBase (P.curve j x)).size}
    (hl : inFrame (P.curve j x) ((T).point z) l) :
    let q := W.solution x hw
    ∃ c : ℂ → ℂ, AnalyticAt ℂ c z ∧ c z ≠ 0 ∧ ∀ᶠ w in 𝓝 z,
      J.value (main M.seed.terms) r ((D r).a w) =
        radial (logMetric m (D r).i ((D r).a w)) (c w)
          (Evaluation.coeff (T) l q.norm.data.cubic w) (Evaluation.coeff (T) l q.norm.data.quad w) ∧
      J.value (other M.seed.terms) r ((D r).a w) =
        radial (logMetric m (D r).i ((D r).a w)) (c w)
          (Evaluation.coeff (T) l q.H w) (Evaluation.coeff (T) l q.I w) := by
  let _ := M.open_map
  obtain ⟨c,hc,hn,hv⟩ := J.central_log hz hl
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hW.equations x hw
  let q := W.solution x hw
  exact ⟨c,hc,hn,
    (hv (main M.seed.terms) q.norm.data.cubic q.norm.data.quad h₁ h₂).and
      (hv (other M.seed.terms) q.H q.I h₃ h₄)⟩

end FrameGauge
end System
end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
