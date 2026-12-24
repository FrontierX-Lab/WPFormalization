import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDelignePassageTransverse
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDelignePassageMarked
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneRegularPoint

/-! Each scalar factor detects exactly the old markings in the regular region. -/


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


variable (hY : chartAtlas Y) (hZ : chartAtlas Z)
    {z : Model e} (hz : z ∈ (Q i).coordinates.domain) (t : Fin n)
    (ht : (F.fixed i hz (𝟙 _)).point =
      (P.curve (F.onIndex i) (F.onChart i z)).prestable.marks t)
    {U : Scheme.{0}} [IsAffine U]
    (r : U ⟶ pullback (F i).chart.span.right (R (F.onIndex i) j).span.left)
    {b : Model e → Point U} (hb : AnalyticPoints b z)
    (hc : ∀ᶠ y in 𝓝 z, b y ≫ r ≫ pullback.fst _ _ = (F i).point y)

open WP.Geometry.SectionConormal
local notation "Pbk" => Scheme.Modules.pullback
local notation "K₁" => actualStableCanonicalModuleLine_arbitraryBase G
local notation "m₀" => (r ≫ B₁) ≫ MarkedChartSpan.left E₁

include hz hc in
omit [IsAffine U] in
theorem numerator_zero (hreg : F.regularPoint i z hz)
    (a : U ⟶ pullback pr p)
    (I : letI := reduced_piece Q i
      (Pbk m₀).obj (conormal (mark hr (Q.family i))) ≅ (Pbk a).obj K₁)
    (E : (Pbk a).obj K₁ ≅ unit U) :
    let c := LocalRead.scalar (hr := hr) i m₀ a I E
    complexPointEval (b z) c = 0 ↔ ∃ t, (F.fixed i hz (𝟙 _)).point =
      (P.curve J (F.onChart i z)).prestable.marks t := by
  let _ := reduced_piece Q i
  let H := F.fixed i hz (𝟙 _)
  intro c
  let e := Scheme.ΓSpecIso (CommRingCat.of ℂ)
  have he : complexPointEval (b z) c = 0 ↔ (b z).appTop c = 0 := by
    change e.hom ((b z).appTop c) = 0 ↔ _
    rw [← map_zero e.hom.hom]
    exact (ConcreteCategory.bijective_of_isIso e.hom).1.eq_iff
  refine he.trans ((LocalRead.scalar_zero (hr := hr) i m₀ a I E (b z)).trans ?_)
  have hm : b z ≫ m₀ = H.x := by
    rw [← Category.assoc (b z), hc.self_of_nhds]
    exact (F i).left _ hz
  rw [hm]
  exact (LocalRead.regular_critical_iff H hreg ((Q i).frames 0)).trans
    (exists_congr fun t => (H.point_eq_iff t).symm)

include hz hc in
theorem denominator_zero (a : U ⟶ pullback pr p) (ha : r ≫ place F R i j = a ≫ ρ)
    (V : (pullback pr p).affineOpens) (c : Γ(pullback pr p, V.val))
    (hV : (actualStableMarkingDivisorIdeal G).ideal V = Ideal.span {c})
    (l : U ⟶ V.val) (hl : l ≫ V.val.ι = a) :
    complexPointEval (b z) (l.appTop (V.val.topIso.inv c)) = 0 ↔
      ∃ t, (F.fixed i hz (𝟙 _)).point = (P.curve J (F.onChart i z)).prestable.marks t := by
  let _ := reduced_piece Q i
  let _ := Deligne.Adjunction.separated G
  let H := F.fixed i hz (𝟙 _)
  have hu : (b z ≫ l) ≫ V.val.ι = b z ≫ a := by rw [Category.assoc, hl]
  have ho : ⊤ ≤ (b z ≫ a) ⁻¹ᵁ V.val := by rw [← hu, Scheme.Hom.comp_preimage]; simp
  have he := test G (b z ≫ a) V ho c hV
  rw [actualMarkedOpenEvaluation_factorization _ _ _ _ hu] at he
  refine he.trans (exists_congr fun t => ?_)
  refine Iff.trans ?_ (H.point_eq_iff t).symm
  have hm : ((b z ≫ r) ≫ B₁) ≫ (E₁).left = H.x := by
    rw [Category.assoc (b z) r, hc.self_of_nhds]
    exact (F i).left _ hz
  have h := marked F R i j p (b z ≫ r) (b z ≫ a)
    (by rw [Category.assoc, ha, Category.assoc]) t
  dsimp only at h
  rw [hm] at h
  exact h.symm

end Passage
end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
