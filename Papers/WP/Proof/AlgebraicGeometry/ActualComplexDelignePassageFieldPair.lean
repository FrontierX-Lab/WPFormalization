import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDelignePassageField
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneFrameCompatible

/-! Smooth cutoffs and local boundedness of the original logarithms. -/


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

local notation "Φ" => field (P := P) i j p q m t u
local notation "val" => Deligne.Split.Vanishing.reading

theorem field_germ
    (hγ : letI := (A).affine
          letI := (P J).affine
          AnalyticPoints γ z)
    (hc : ∀ᶠ y in 𝓝 z, γ y ≫ B₁ = (F i).point y)
    (hq : ∀ᶠ y in 𝓝 z, γ y ≫ place F R i j = q y ≫ ρ)
    (hz : z ∈ (Q i).coordinates.domain) (hu : AnalyticAt ℂ u z) (hn : u z ≠ 0)
    (ht : inFrame G (q z) t) (v : PowerPair G) (hv : Avoid v.cubic v.quad (q z) t) :
    InFrame m i (Φ v) z ∨ Escapes (Φ v) z := by
  apply quotientLog_germ m hz
  · exact scaled_analytic F R i j p γ q t u hγ hc hq hu ht _
  · exact scaled_analytic F R i j p γ q t u hγ hc hq hu ht _
  exact hv.imp (scaled_ne (P := P) j p q t u _ hn).mpr
    (scaled_ne (P := P) j p q t u _ hn).mpr

theorem field_regular
    (hγ : letI := (A).affine
          letI := (P J).affine
          AnalyticPoints γ z)
    (hc : ∀ᶠ y in 𝓝 z, γ y ≫ B₁ = (F i).point y)
    (hq : ∀ᶠ y in 𝓝 z, γ y ≫ place F R i j = q y ≫ ρ)
    (hz : z ∈ (Q i).coordinates.domain) (hu : AnalyticAt ℂ u z) (hn : u z ≠ 0)
    (ht : inFrame G (q z) t) (v : PowerPair G)
    (hv : val G v.cubic t (q z) ≠ 0 ∧ val G v.quad t (q z) ≠ 0) :
    InFrame m i (Φ v) z := by
  apply quotientLog_regular m hz
  · exact scaled_analytic F R i j p γ q t u hγ hc hq hu ht _
  · exact scaled_analytic F R i j p γ q t u hγ hc hq hu ht _
  · exact (scaled_ne (P := P) j p q t u _ hn).mpr hv.1
  exact (scaled_ne (P := P) j p q t u _ hn).mpr hv.2

open Deligne.Symbol

theorem field_pair
    (hγ : letI := (A).affine
          letI := (P J).affine
          AnalyticPoints γ z)
    (hc : ∀ᶠ y in 𝓝 z, γ y ≫ B₁ = (F i).point y)
    (hq : ∀ᶠ y in 𝓝 z, γ y ≫ place F R i j = q y ≫ ρ)
    (hz : z ∈ (Q i).coordinates.domain) (hu : AnalyticAt ℂ u z) (hn : u z ≠ 0)
    (ht : inFrame G (q z) t) {a b : ℕ} (T : Terms G a b) (hv : Distinct T (q z) t) :
    InFrame m i (Φ (main T)) z ∨ InFrame m i (Φ (other T)) z := by
  apply Or.imp (field_regular F R i j p γ q m t u hγ hc hq hz hu hn ht (main T))
    (field_regular F R i j p γ q m t u hγ hc hq hz hu hn ht (other T))
  have h₁ := hv.cc
  have h₂ := hv.cq
  have h₃ := hv.qc
  have h₄ := hv.qq
  unfold Avoid at h₁ h₂ h₃ h₄
  tauto

end Passage
end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
