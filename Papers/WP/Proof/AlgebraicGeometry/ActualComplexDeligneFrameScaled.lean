import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneFrameGauge

/-! Evaluation in the frame of the new marking defines an analytic
coefficient independent of the choice of logarithmic frame. -/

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

def scaled (r : Fin S.size) {a : ℕ} (v : actualStablePowerPiece G a) (y : Model e) : ℂ :=
  let i := (inFrame.exists_at G ((t r) y)).choose
  H.b r i y ^ a * u G v i ((t r) y)

variable [IsOpenImmersion p] {r : Fin S.size}

theorem scaled_germ (hz : z ∈ (K r)) {i : Fin I} (hi : inFrame G ((t r) ((D r).a z)) i)
    {a : ℕ} (v : actualStablePowerPiece G a) :
    H.scaled r v =ᶠ[𝓝 ((D r).a z)] fun y => H.b r i y ^ a * u G v i ((t r) y) := by
  filter_upwards [H.transition r z hz i hi,
    (D r).near_frame R hx p s hs hz hi] with y ht hy
  let l := (inFrame.exists_at G ((t r) y)).choose
  have hl : inFrame G ((t r) y) l := (inFrame.exists_at G ((t r) y)).choose_spec
  change H.b r l y ^ a * u G v l ((t r) y) = _
  rw [ht l hl,reading_change v hy hl,mul_pow]
  ring

theorem scaled_analytic (hz : z ∈ (K r)) {a : ℕ} (v : actualStablePowerPiece G a) :
    AnalyticAt ℂ (H.scaled r v) ((D r).a z) := by
  obtain ⟨i,hi⟩ := inFrame.exists_at G ((t r) ((D r).a z))
  exact (((H.analytic r z hz i hi).pow _).mul
    ((D r).analytic_reading R hx p s hs hz hi v)).congr (H.scaled_germ hz hi v).symm

theorem scaled_zero (hz : z ∈ (K r)) {i : Fin I} (hi : inFrame G ((t r) ((D r).a z)) i)
    {a : ℕ} (v : actualStablePowerPiece G a) :
    H.scaled r v ((D r).a z) = 0 ↔ u G v i ((t r) ((D r).a z)) = 0 := by
  rw [(H.scaled_germ hz hi v).self_of_nhds]
  exact mul_eq_zero_iff_left (pow_ne_zero a (H.nonzero r z hz i hi))

end FrameGauge
end System
end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
