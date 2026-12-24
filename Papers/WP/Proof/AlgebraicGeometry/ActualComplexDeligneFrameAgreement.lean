import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneFrameLogReading

/-! On a moving overlap the same regular sections are evaluated at the
same lifted point. Their logarithms agree even when a coefficient is zero. -/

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

theorem value_change (q : PowerPair G) (r l : Fin S.size)
    (hz : z ∈ (S.disk r).overlap (S.disk l)) :
    ∀ᶠ w in 𝓝 (x,z), H.value q r ((L r) w) = H.value q l ((L l) ((N r l) w)) := by
  obtain ⟨ht,h⟩ := (S.disk r).moves (S.disk l) hz
  have hd := ball_subset_closedBall hz.1
  have hl := ball_subset_closedBall ht
  have hc := (D r).cross_at (D l) R hx he hY hZ hd hl h
  have hmove := (D r).lifted_change R hx p s hs (D l) he hY hZ hz
  have hp := hmove.self_of_nhds.1
  rw [hc,(D l).sheet_at R hx he hY hZ hl,(D r).sheet_at R hx he hY hZ hd] at hp
  obtain ⟨i,hi⟩ := inFrame.exists_at G ((t r) ((D r).a z))
  have hi' : inFrame G ((t l) ((D l).a ((S.disk r).transfer (S.disk l) z))) i := by
    rw [hp]
    exact hi
  have hu := ((D r).sheet_near R hx he hY hZ hd).1.continuousAt.tendsto
  rw [(D r).sheet_at R hx he hY hZ hd] at hu
  have hv := ((D l).sheet_near R hx he hY hZ hl).1.continuousAt.tendsto
  rw [(D l).sheet_at R hx he hY hZ hl] at hv
  have hw := ((D r).cross_overlap (D l) R hx he hY hZ hz).1.continuousAt.tendsto
  rw [hc] at hw
  filter_upwards [hu.eventually (H.value_germ q hd hi),
    hw.eventually (hv.eventually (H.value_germ q hl hi')),hmove,H.metric r l z hz i hi]
    with v h₁ h₂ h₃ h₄
  rw [h₁,h₂,h₃.1,h₄]

end FrameGauge
end System
end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
