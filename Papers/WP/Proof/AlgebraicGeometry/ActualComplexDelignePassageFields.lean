import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDelignePassageFieldPair

/-! Two local cutoff fields and a uniform bound for one uncut logarithm. -/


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

open Deligne.Symbol

theorem near_bound {f : Model e → ℝ} (h : InFrame m i f z) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ v in 𝓝 z, ‖f v‖ < b ∧ InFrame m i f v := by
  refine ⟨‖f z‖ + 1, by positivity, ?_⟩
  exact (h.smooth.continuousAt.norm.eventually (gt_mem_nhds (lt_add_one _))).and h.near

local notation "Φ" t:max u:max => field (P := P) i j p q m t u
local notation "o" => IsLocalRing.closedPoint ℂ

theorem fields
    (hγ : letI := (A).affine
          letI := (P J).affine
          AnalyticPoints γ z)
    (hc : ∀ᶠ y in 𝓝 z, γ y ≫ B₁ = (F i).point y)
    (hq : ∀ᶠ y in 𝓝 z, γ y ≫ place F R i j = q y ≫ ρ)
    (hY : chartAtlas Y) (hZ : chartAtlas Z)
    (hz : z ∈ (Q i).coordinates.domain) (hreg : F.regularPoint i z hz)
    {a b : ℕ} (T : Terms G a b) (hap : (q z ≫ σ) o ∈ apartLocus T)
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) (h₀ : φ 0 = 0) :
    ∃ (t : Fin (𝒜).size) (u : Model e → ℂ), AnalyticAt ℂ u z ∧ u z ≠ 0 ∧
      Represents F R i j p γ q z t u ∧
      (∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ (φ ∘ (Φ t u) (main T)) y ∧
        ContDiffAt ℝ ∞ (φ ∘ (Φ t u) (other T)) y) ∧
      ∃ B₀ : ℝ, 0 < B₀ ∧ ∀ᶠ y in 𝓝 z,
        (‖(Φ t u) (main T) y‖ < B₀ ∧ InFrame m i ((Φ t u) (main T)) y) ∨
        (‖(Φ t u) (other T) y‖ < B₀ ∧ InFrame m i ((Φ t u) (other T)) y) := by
  obtain ⟨t, ht⟩ := inFrame.exists_at G (q z)
  obtain ⟨u, hu, hn, hr'⟩ := local_unit F R i j p γ q hγ hc hq hY hZ hz hreg t ht
  have hd : Distinct T (q z) t := distinct_of_apart ht (z := q z ≫ σ) rfl hap
  have h₁ := field_germ F R i j p γ q m t u hγ hc hq hz hu hn ht (main T) hd.first
  have h₂ := field_germ F R i j p γ q m t u hγ hc hq hz hu hn ht (other T) hd.second
  refine ⟨t, u, hu, hn, hr', (smooth_cut h₁ hφ hk h₀).and (smooth_cut h₂ hφ hk h₀), ?_⟩
  rcases field_pair F R i j p γ q m t u hγ hc hq hz hu hn ht T hd with h | h
  · obtain ⟨c, hc', hb⟩ := near_bound i m h
    exact ⟨c, hc', hb.mono fun _ ha => Or.inl ha⟩
  obtain ⟨c, hc', hb⟩ := near_bound i m h
  exact ⟨c, hc', hb.mono fun _ ha => Or.inr ha⟩

end Passage
end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
