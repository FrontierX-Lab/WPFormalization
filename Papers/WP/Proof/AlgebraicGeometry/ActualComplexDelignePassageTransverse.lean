import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDelignePassageJets
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneRegularCritical

/-! Transversality of both scalar factors on the lifted affine neighborhood. -/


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


theorem derivative_ne {U : Scheme.{0}} [IsAffine U] {z : Model e} {b : Model e → Point U}
    (hb : AnalyticPoints b z) (c : Γ(U, ⊤))
    (h : complexPointEval (b z) c = 0) (v : Model e) (hv : Jet.read (Jet.point hb v) c ≠ 0) :
    fderiv ℂ (fun y => complexPointEval (b y) c) z ≠ 0 := by
  intro h'
  apply hv
  rw [Jet.point_value]
  refine TrivSqZeroExt.ext h ?_
  change fderiv ℂ (fun y => complexPointEval (b y) c) z v = 0
  rw [h', _root_.zero_apply]

open Jet (red base)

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

include hY hZ ht hb hc in
theorem numerator (a : U ⟶ pullback pr p)
    (I : letI := reduced_piece Q i
      (Pbk m₀).obj (conormal (mark hr (Q.family i))) ≅ (Pbk a).obj K₁)
    (E : (Pbk a).obj K₁ ≅ unit U) :
    let c := LocalRead.scalar (hr := hr) i m₀ a I E
    complexPointEval (b z) c = 0 → fderiv ℂ (fun y => complexPointEval (b y) c) z ≠ 0 := by
  let _ := reduced_piece Q i
  intro c h
  obtain ⟨v, hv⟩ := fresh_at F R i j hY hZ hz t ht r hb hc
  exact derivative_ne hb c h v (Jet.read_ne _ _
    (fun h' => hv ((LocalRead.scalar_zero (hr := hr) i m₀ a I E _).mp h')))

include hY hZ ht hb hc in
theorem denominator [Mono p] (a : U ⟶ pullback pr p) (ha : r ≫ place F R i j = a ≫ ρ)
    (V : (pullback pr p).affineOpens) (c : Γ(pullback pr p, V.val))
    (hV : (actualStableMarkingDivisorIdeal G).ideal V = Ideal.span {c})
    (l : U ⟶ V.val) (hl : l ≫ V.val.ι = a) :
    let d' := l.appTop (V.val.topIso.inv c)
    complexPointEval (b z) d' = 0 → fderiv ℂ (fun y => complexPointEval (b y) d') z ≠ 0 := by
  intro d' h
  obtain ⟨v, hv, hn⟩ := vertical_at F R i j p hY hZ hz t ht r hb hc a ha
  apply derivative_ne hb d' h v
  let u := Jet.point hb v ≫ a
  have hu : (Jet.point hb v ≫ l) ≫ V.val.ι = u := by rw [Category.assoc, hl]
  have ho : ⊤ ≤ u ⁻¹ᵁ V.val := by rw [← hu, Scheme.Hom.comp_preimage]; simp
  have hn' := coefficient_jet G V c hV u ho (red ≫ u ≫ σ) hv hn
  rw [actualMarkedOpenEvaluation_factorization _ _ _ _ hu] at hn'
  exact hn'

end Passage
end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
