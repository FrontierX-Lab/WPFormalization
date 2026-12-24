import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneFrameScaled

/-! The corrected quotient logarithm is the logarithm of the metric
weighted scalar norm, with the prescribed zero value at both divisors. -/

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

private theorem log_mul (a b c : ℂ) (r : ℝ) (hr : 0 < r) (hc : c ≠ 0) :
    (if c ^ 3 * a = 0 ∨ c ^ 2 * b = 0 then 0 else
      Real.log r + Real.log (Complex.normSq (c ^ 3 * a / (c ^ 2 * b)))) =
    if a = 0 ∨ b = 0 then 0 else
      Real.log (r * Complex.normSq c * Complex.normSq (a / b)) := by
  simp only [mul_eq_zero_iff_left (pow_ne_zero 3 hc),mul_eq_zero_iff_left (pow_ne_zero 2 hc)]
  split
  · rfl
  next h =>
    obtain ⟨ha,hb⟩ := not_or.mp h
    have hq : c ^ 3 * a / (c ^ 2 * b) = c * (a / b) := by field_simp
    rw [hq,map_mul, mul_assoc,Real.log_mul hr.ne'
      (mul_ne_zero (Complex.normSq_pos.mpr hc).ne'
        (Complex.normSq_pos.mpr (div_ne_zero ha hb)).ne')]

def value (q : PowerPair G) (r : Fin S.size) :=
  quotientLog m (D r).i (H.scaled r q.cubic) (H.scaled r q.quad)

def logValue {W : StableMarkedCurveFamily (pt B) g n} (q : PowerPair W)
    (i : Fin (actualStableLogarithmicFiniteFrames_arbitraryBase W).size)
    (y : Point W.prestable.curve) (a : ℝ) :=
  if u W q.cubic i y = 0 ∨ u W q.quad i y = 0 then 0
  else Real.log (a * Complex.normSq (u W q.cubic i y / u W q.quad i y))

variable [IsOpenImmersion p] {r : Fin S.size}

theorem value_germ (q : PowerPair G) (hz : z ∈ (K r))
    {i : Fin I} (hi : inFrame G ((t r) ((D r).a z)) i) :
    ∀ᶠ v in 𝓝 ((D r).a z), H.value q r v =
      logValue q i ((t r) v) (m.normSq (D r).i v * Complex.normSq (H.b r i v)) := by
  filter_upwards [H.scaled_germ hz hi q.cubic, H.scaled_germ hz hi q.quad,
    (H.analytic r z hz i hi).continuousAt.eventually_ne (H.nonzero r z hz i hi),
    (Q (D r).i).coordinates.isOpen.eventually_mem ((D r).lands z)] with v hv hw hn hy
  rw [value,quotientLog,hv,hw]
  exact log_mul _ _ _ _ (m.positive _ _ hy) hn

end FrameGauge
end System
end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
