import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDelignePassageRefine
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneFramePatches

/-! Analytic local readings of powers along a lifted point. -/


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


theorem analytic_section
    (hγ : letI := (A).affine
          letI := (P J).affine
          AnalyticPoints γ z)
    (hc : ∀ᶠ y in 𝓝 z, γ y ≫ B₁ = (F i).point y)
    (hq : ∀ᶠ y in 𝓝 z, γ y ≫ place F R i j = q y ≫ ρ)
    {V : (𝒳).Opens} (c : Γ(𝒳, V)) (hV : ⊤ ≤ q z ⁻¹ᵁ V) :
    AnalyticAt ℂ (fun y => Patch.reading V c (q y)) z := by
  have hW : Set.range (q z) ⊆ Set.range V.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨w, rfl⟩
    exact hV (Set.mem_univ w)
  let v := IsOpenImmersion.lift V.ι (q z) hW
  obtain ⟨U, _, r, l, b, _, hb, hv⟩ :=
    refine_lift F R i j p γ q hγ hc hq V.ι v (IsOpenImmersion.lift_fac _ _ _)
  apply (hb.self_of_nhds (l.appTop (V.topIso.inv c))).congr
  filter_upwards [hv] with y hy
  have h : (b y ≫ l) ≫ V.ι = q y := (Category.assoc _ _ _).trans hy.2.2
  have ho : ⊤ ≤ q y ⁻¹ᵁ V := by rw [← h, Scheme.Hom.comp_preimage]; simp
  rw [Patch.reading_eq _ ho, actualMarkedOpenEvaluation_factorization _ _ ho _ h]
  rfl

theorem analytic_power
    (hγ : letI := (A).affine
          letI := (P J).affine
          AnalyticPoints γ z)
    (hc : ∀ᶠ y in 𝓝 z, γ y ≫ B₁ = (F i).point y)
    (hq : ∀ᶠ y in 𝓝 z, γ y ≫ place F R i j = q y ≫ ρ)
    {t : Fin (𝒜).size} (ht : inFrame G (q z) t) {d' : ℕ}
    (v : actualStablePowerPiece G d') :
    AnalyticAt ℂ (fun y => Deligne.Split.Vanishing.reading G v t (q y)) z :=
  analytic_section F R i j p γ q hγ hc hq _ ht.inside

end Passage
end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
