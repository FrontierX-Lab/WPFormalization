import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetFrameQuotient
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDelignePassageAnalytic
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDelignePassageLocalUnit
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneFrameLogReading

/-! Raw logarithmic values in a local analytic frame. -/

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

namespace Passage

variable (F : Projection (stableSystem hr) Q P) (R : P.Pairs)
    (i : Index Z) (j : Index Y)

local notation "J" => F.onIndex i
local notation "A" => R J j

local notation:max "pt " B:max => Spec (CommRingCat.of B)
variable {B : Type} [CommRing B] (p : pt B ⟶ (P.family j).base)
local notation "pr" => PointedPrestableFamily.projection
  (StableMarkedCurveFamily.prestable (StableMarkedFamilyOver.family (P.family j)))
local notation "G" => cartesianStableFamily (StableMarkedFamilyOver.family (P.family j)) p

open Deligne.MarkTest

local notation "L" => MarkedChartSpan.right (ComparisonChart.span (Landing.chart (F i)))
local notation "M" => MarkedChartSpan.left (Pair.span A)
local notation "B₁" => pullback.fst L M
local notation "V₁" => pullback.snd L M

open Vertical Position
local notation "E₁" => ComparisonChart.span (Landing.chart (F i))
local notation "E₂" => Pair.span A
local notation "σ" => pullback.snd pr p
local notation "ρ" => pullback.fst pr p

open Deligne.Adjunction Deligne.Split.Vanishing
local notation "𝒜" => actualStableLogarithmicFiniteFrames_arbitraryBase G
local notation "𝒳" => PointedPrestableFamily.curve (StableMarkedCurveFamily.prestable G)
local notation "𝒪" => charts G
local notation "K₁" => actualStableCanonicalModuleLine_arbitraryBase G

variable [IsOpenImmersion p]
    {z : Model e} (γ : Model e → Point
      (pullback (F i).chart.span.right (R (F.onIndex i) j).span.left))
    (q : Model e → Point (pullback (P.family j).family.prestable.projection p))

open System.FrameGauge Deligne
variable [∀ a, LocallyOfFiniteType (Z a).ground]
    {V : Q.Pairs} (m : Hermitian.Metric (line V 0))
    (t : Fin (actualStableLogarithmicFiniteFrames_arbitraryBase
      (cartesianStableFamily (P.family j).family p)).size)
    (u : Model e → ℂ)

def scaled {a : ℕ} (v : actualStablePowerPiece G a) (y : Model e) :=
  u y ^ a * Deligne.Split.Vanishing.reading G v t (q y)

def field (v : PowerPair G) :=
  quotientLog m i (scaled (P := P) j p q t u v.cubic) (scaled (P := P) j p q t u v.quad)

omit [∀ a, LocallyOfFiniteType (Z a).ground] in
theorem scaled_analytic
    (hγ : letI := (A).affine
          letI := (P J).affine
          AnalyticPoints γ z)
    (hc : ∀ᶠ y in 𝓝 z, γ y ≫ B₁ = (F i).point y)
    (hq : ∀ᶠ y in 𝓝 z, γ y ≫ place F R i j = q y ≫ ρ)
    (hu : AnalyticAt ℂ u z) (ht : inFrame G (q z) t)
    {a : ℕ} (v : actualStablePowerPiece G a) : AnalyticAt ℂ (scaled (P := P) j p q t u v) z :=
  (hu.pow a).mul (analytic_power F R i j p γ q hγ hc hq ht v)

omit [IsOpenImmersion p] in
theorem scaled_ne {a : ℕ} (v : actualStablePowerPiece G a) (hu : u z ≠ 0) :
    scaled (P := P) j p q t u v z ≠ 0 ↔ Deligne.Split.Vanishing.reading G v t (q z) ≠ 0 :=
  not_congr (mul_eq_zero_iff_left (pow_ne_zero a hu))

private theorem log_mul (a b c : ℂ) (r : ℝ) (hr : 0 < r) (hc : c ≠ 0) :
    (if c ^ 3 * a = 0 ∨ c ^ 2 * b = 0 then 0 else
      Real.log r + Real.log (Complex.normSq (c ^ 3 * a / (c ^ 2 * b)))) =
    if a = 0 ∨ b = 0 then 0 else
      Real.log (r * Complex.normSq c * Complex.normSq (a / b)) := by
  simp only [mul_eq_zero_iff_left (pow_ne_zero 3 hc), mul_eq_zero_iff_left (pow_ne_zero 2 hc)]
  split
  · rfl
  next h =>
    obtain ⟨ha, hb⟩ := not_or.mp h
    have hq : c ^ 3 * a / (c ^ 2 * b) = c * (a / b) := by field_simp
    rw [hq, map_mul, mul_assoc, Real.log_mul hr.ne'
      (mul_ne_zero (Complex.normSq_pos.mpr hc).ne'
        (Complex.normSq_pos.mpr (div_ne_zero ha hb)).ne')]

omit [IsOpenImmersion p] in
theorem field_eq (v : PowerPair G) (hz : z ∈ (Q i).coordinates.domain) (hu : u z ≠ 0) :
    field (P := P) i j p q m t u v z = logValue v t (q z) (m.normSq i z * Complex.normSq (u z)) :=
  log_mul _ _ _ _ (m.positive _ _ hz) hu

end Passage
end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
