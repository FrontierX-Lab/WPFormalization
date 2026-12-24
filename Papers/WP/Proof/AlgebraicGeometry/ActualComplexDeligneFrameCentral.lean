import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneFrameSpecialization
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetMarkFibre
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneFramePair

/-! Along the central disk, the actual coefficients and the specialized
holomorphic equations differ by the powers of a single holomorphic unit. -/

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

def specialization (p : pt B ⟶ (P.family j).base) (s : Model d → Point (pt B))
    (hs : ∀ᶠ y in 𝓝 x, s y ≫ p = (P j).coordinates.point y) :
    ringOf (cartesianStableFamily base p) →+* ringOf (P.curve j x) :=
  let h := hs.self_of_nhds
  specializeAt base p (s x) h

local notation "U₀" => specialization p s hs
local notation "C₀" => Pieces.curve P j x
local notation "T" => System.disk S r

theorem central (hz : z ∈ ball (0 : ℂ) (S.disk r).r)
    {l : Fin (actualStableLogarithmicFiniteFrames_arbitraryBase (P.curve j x)).size}
    (hl : inFrame (P.curve j x) ((T).point z) l) :
    ∃ c : ℂ → ℂ, AnalyticAt ℂ c z ∧ c z ≠ 0 ∧
      ∀ {a j' : ℕ} (v : actualStablePowerPiece G a) (C : Cut (C₀) a j'),
        (U₀) v.val = C.eqn → ∀ᶠ w in 𝓝 z, H.scaled r v ((D r).a w) =
          c w ^ a * Evaluation.coeff (T) l C w := by
  have hz' := ball_subset_closedBall hz
  obtain ⟨i,hi⟩ := inFrame.exists_at G ((t r) ((D r).a z))
  have hp₀ := hs.self_of_nhds
  have hp := compares_at base p (s x) hp₀ (T)
    («t» := fun w => (t r) ((D r).a w)) hz' (by
      filter_upwards [isOpen_ball.eventually_mem hz] with w hw
      rw [(D r).fibre_at R hx p s hs (ball_subset_closedBall hw),Category.assoc,
        Patch.fibre_fst]) hi hl
  obtain ⟨c,hc,hn,hv⟩ := hp
  have hd := (D r).analytic z hz'
  refine ⟨fun w => H.b r i ((D r).a w) * c w,
    ((H.analytic r z hz' i hi).comp hd).mul hc,
    mul_ne_zero (H.nonzero r z hz' i hi) hn,?_⟩
  intro a j' v C h
  filter_upwards [hd.continuousAt.eventually (H.scaled_germ hz' hi v),hv v C h]
    with w hw he
  rw [hw,he,mul_pow,mul_assoc]

end FrameGauge
end System
end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
