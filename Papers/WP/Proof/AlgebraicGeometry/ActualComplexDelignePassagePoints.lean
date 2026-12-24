import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDelignePassageFields
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneRegularLogCompare

/-! Read both raw fields on each nearby smooth fibre outside the markings. -/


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
local notation "Q₀" => Pieces.family Q i

omit [IsOpenImmersion p] in
theorem points (hu : AnalyticAt ℂ u z) (hn : u z ≠ 0)
    (h : Represents F R i j p γ q z t u) :
    ∀ᶠ y in 𝓝 z, Away (P := P) j p (q y) → ∀ a : Point (pt B),
      q y ≫ σ = a → ∀ hS : Smooth (cartesianStableFamily G a).prestable.projection,
        letI := hS
        ∃ (hy : y ∈ (Q i).coordinates.domain)
          (b : P.curve J (F.onChart i y) ⟶ cartesianStableFamily G a),
          let W := F.fixed i hy b
          let c := W.point ≫ pullback.fst (G).prestable.projection a
          c = q y ∧ inFrame G c t ∧ logFibre G a W ((Q i).frames 0) t (u y) ∧
          ∀ v : PowerPair G, (Φ) v y =
            logValue v t c (m.normSq i y * Complex.normSq (u y)) := by
  filter_upwards [h.1, h.2.2, hu.continuousAt.eventually_ne hn] with y ht hg hne
  intro ho a ha hS
  subst a
  obtain ⟨hy, b, _, hc, hv⟩ := hg ho hS
  refine ⟨hy, b, hc.symm, ?_, hv, ?_⟩
  · exact hc ▸ ht
  intro v
  erw [← hc]
  exact field_eq (P := P) i j p q m t u v hy hne

end Passage
end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
