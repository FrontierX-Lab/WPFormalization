import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneFrameCentral

/-! Logarithmic quotient germs with the two specialized equations. -/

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

def radial (a : ℝ) (c p q : ℂ) : ℝ :=
  if p = 0 ∨ q = 0 then 0 else a + Real.log (Complex.normSq (c * (p / q)))

private theorem radial_value (a : ℝ) (c p q : ℂ) (hc : c ≠ 0) :
    (if c ^ 3 * p = 0 ∨ c ^ 2 * q = 0 then 0 else
      a + Real.log (Complex.normSq (c ^ 3 * p / (c ^ 2 * q)))) = radial a c p q := by
  simp only [radial,mul_eq_zero_iff_left (pow_ne_zero 3 hc),
    mul_eq_zero_iff_left (pow_ne_zero 2 hc)]
  split
  · rfl
  next h =>
    have hq := (not_or.mp h).2
    rw [show c ^ 3 * p / (c ^ 2 * q) = c * (p / q) by field_simp]

theorem central_log (hz : z ∈ ball (0 : ℂ) (S.disk r).r)
    {l : Fin (actualStableLogarithmicFiniteFrames_arbitraryBase (P.curve j x)).size}
    (hl : inFrame (P.curve j x) ((T).point z) l) :
    ∃ c : ℂ → ℂ, AnalyticAt ℂ c z ∧ c z ≠ 0 ∧
      ∀ {a j' : ℕ} (q : PowerPair G) (C : Cut (C₀) 3 a) (E : Cut (C₀) 2 j'),
        (U₀) q.cubic.val = C.eqn → (U₀) q.quad.val = E.eqn → ∀ᶠ w in 𝓝 z,
          H.value q r ((D r).a w) = radial (logMetric m (D r).i ((D r).a w))
            (c w) (Evaluation.coeff (T) l C w) (Evaluation.coeff (T) l E w) := by
  obtain ⟨c,hc,hn,hv⟩ := H.central hz hl
  refine ⟨c,hc,hn,?_⟩
  intro a j' q C E hp hq
  filter_upwards [hv q.cubic C hp,hv q.quad E hq,hc.continuousAt.eventually_ne hn] with
    w hw he hw'
  rw [value,quotientLog,hw,he]
  exact radial_value _ _ _ _ hw'

end FrameGauge
end System
end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
