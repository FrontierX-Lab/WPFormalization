import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneFrameAgreement
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetDiskLogEquations

/-! The actual cubic and quadratic sections give compatible logarithmic equations. -/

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


variable [IsOpenImmersion p]
open Deligne Deligne.Symbol Moving Moving.FibreIntegral

theorem equations (q : PowerPair G)
    (ha : ∀ r z, z ∈ (K r) → ∀ i, inFrame G ((t r) ((D r).a z)) i →
      Avoid q.cubic q.quad ((t r) ((D r).a z)) i) :
    S.LogEquations R hx he hY hZ m (fun r => H.scaled r q.cubic)
      (fun r => H.scaled r q.quad) := by
  constructor
  · intro r z hz
    obtain ⟨i,hi⟩ := inFrame.exists_at G ((t r) ((D r).a z))
    rw [(D r).sheet_at R hx he hY hZ hz]
    refine ⟨H.scaled_analytic hz q.cubic, H.scaled_analytic hz q.quad, ?_⟩
    rw [Ne, Ne, H.scaled_zero hz hi q.cubic, H.scaled_zero hz hi q.quad]
    exact ha r z hz i hi
  · intro r l z hz
    exact H.value_change q r l (Motion.expand r l hz).1

private theorem pair_or {a b c d : Prop} (h₁ : a ∨ c) (h₂ : a ∨ d)
    (h₃ : b ∨ c) (h₄ : b ∨ d) : (a ∧ b) ∨ (c ∧ d) := by
  tauto

theorem regular_pair (b : TripleFrame base) (M : High G)
    (a : Seed p b M (s x)) (r : Fin S.size) (hz : z ∈ (K r)) :
    (H.scaled r (main a.terms).cubic ((L r) (x,z)) ≠ 0 ∧
      H.scaled r (main a.terms).quad ((L r) (x,z)) ≠ 0) ∨
    (H.scaled r (other a.terms).cubic ((L r) (x,z)) ≠ 0 ∧
      H.scaled r (other a.terms).quad ((L r) (x,z)) ≠ 0) := by
  obtain ⟨i,hi⟩ := inFrame.exists_at G ((t r) ((D r).a z))
  have h := (D r).seed_distinct R hx p s hs b M a hz hi
  rw [(D r).sheet_at R hx he hY hZ hz]
  simp only [Ne, H.scaled_zero hz hi]
  exact pair_or h.cc h.cq h.qc h.qq

end FrameGauge
end System
end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
