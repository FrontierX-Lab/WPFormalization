import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneFrameCentral
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneGeometricPoint

/-! Transversality of the actual lifted powers at the four reduced divisors. -/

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

private theorem simple_of_unit {c f q : ℂ → ℂ} {a : ℕ}
    (hc : AnalyticAt ℂ c 0) (hn : c 0 ≠ 0)
    (hf : AnalyticAt ℂ f 0) (hz : f 0 = 0) (hd : deriv f 0 ≠ 0)
    (he : ∀ᶠ z in 𝓝 (0 : ℂ), q z = c z ^ a * f z) :
    q 0 = 0 ∧ deriv q 0 ≠ 0 := by
  have h : q =ᶠ[𝓝 (0 : ℂ)] c ^ a * f := he
  rw [h.eq_of_nhds,h.deriv_eq,deriv_mul (hc.pow a).differentiableAt hf.differentiableAt,
    Pi.mul_apply,Pi.pow_apply,hz,mul_zero,mul_zero,zero_add]
  exact ⟨rfl,mul_ne_zero (pow_ne_zero a hn) hd⟩

theorem scaled_simple {a b : ℕ} (v : actualStablePowerPiece G a)
    (C : Cut (C₀) a b) (hv : (U₀) v.val = C.eqn) (ha : 0 < a)
    {i : Fin b} (A : Evaluation.Place C i) (hg : Evaluation.Geometric C)
    (hp : (T).point 0 = A.point) :
    H.scaled r v ((D r).a 0) = 0 ∧ deriv (H.scaled r v ∘ (D r).a) 0 ≠ 0 := by
  obtain ⟨l,hl⟩ := inFrame.exists_at (C₀) ((T).point 0)
  have hl' := hl.inside
  rw [hp] at hl'
  have hz := mem_ball_self (x := (0 : ℂ)) (T).pos
  obtain ⟨c,hc,hn,hv'⟩ := H.central hz hl
  obtain ⟨h₁,h₂⟩ := A.simple (T) ha hg hp hl'
  exact simple_of_unit (q := H.scaled r v ∘ (D r).a) hc hn
    (Evaluation.coeff_analytic (T) (ball_subset_closedBall hz) hl.inside C) h₁ h₂ (hv' v C hv)

end FrameGauge
end System
end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
