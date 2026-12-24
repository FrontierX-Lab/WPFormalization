import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneFrameSimple
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneMovingFactor

/-! The four geometric divisors give analytic moving roots in the actual thickened disks. -/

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
variable [IsOpenImmersion p] {r : Fin S.size}

local notation "U₀" => specialization p s hs
local notation "C₀" => Pieces.curve P j x
local notation "T" => System.disk S r

theorem scaled_moving {a b : ℕ} (v : actualStablePowerPiece G a)
    (C : Cut (C₀) a b) (hv : (U₀) v.val = C.eqn) (ha : 0 < a)
    {i : Fin b} (A : Evaluation.Place C i) (hg : Evaluation.Geometric C)
    (hp : (T).point 0 = A.point) :
    ∃ (q : Model d → ℂ) (c : Model d × ℂ → ℂ),
      AnalyticAt ℂ q x ∧ q x = 0 ∧ AnalyticAt ℂ c (x, 0) ∧ c (x, 0) ≠ 0 ∧
        ∀ᶠ w in 𝓝 (x, (0 : ℂ)), H.scaled r v ((L r) w) = (w.2 - q w.1) * c w ∧ c w ≠ 0 := by
  obtain ⟨h₁,h₂⟩ := H.scaled_simple v C hv ha A hg hp
  have hz := mem_closedBall_self (x := (0 : ℂ)) (T).pos.le
  have hs' := ((D r).sheet_near R hx he hY hZ hz).1
  have ht := (D r).sheet_at R hx he hY hZ hz
  have h := (H.scaled_analytic hz v).comp_of_eq hs' ht
  have hq : (fun w : ℂ => H.scaled r v ((L r) (x,w))) =ᶠ[𝓝 0] H.scaled r v ∘ (D r).a := by
    filter_upwards [closedBall_mem_nhds (0 : ℂ) (T).pos] with w hw
    rw [(D r).sheet_at R hx he hY hZ hw]
    rfl
  exact Division.moving_factor h (hq.eq_of_nhds.trans h₁) (hq.deriv_eq.symm ▸ h₂)

end FrameGauge
end System
end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
