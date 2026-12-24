import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDelignePassageRepresents
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDelignePassageLogRatio

/-! Construct the logarithmic unit in compatible affine frames at a regular point. -/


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


open WP.Geometry.SectionConormal.Comparison
local notation "L₁" => MarkedChartSpan.left E₁

set_option maxHeartbeats 2200000 in
-- Both pullback charts, the graph and the conormal carry their individual frame maps.
theorem unit_on
    (hγ : letI := (A).affine
          letI := (P J).affine
          AnalyticPoints γ z)
    (hc : ∀ᶠ y in 𝓝 z, γ y ≫ B₁ = (F i).point y)
    (hq : ∀ᶠ y in 𝓝 z, γ y ≫ place F R i j = q y ≫ ρ)
    (hY : chartAtlas Y) (hZ : chartAtlas Z)
    (hz : z ∈ (Q i).coordinates.domain) (hreg : F.regularPoint i z hz)
    (t : Fin (𝒜).size) (V : (𝒳).affineOpens) (hl : V.val ≤ 𝒪 t)
    {O : (𝒳).Opens} [Smooth (O.ι ≫ (G).prestable.projection)] (hO : V.val ≤ O)
    (m : (K₁).over V.val ≅ SheafOfModules.unit ((𝒳).ringCatSheaf.over V.val))
    (hu : ⊤ ≤ q z ⁻¹ᵁ V.val) :
    let c := inclusion G V (actualOpenFrameSections m le_rfl)
      (actualOpenFrameSections ((𝒜).frame t) hl)
    (actualStableMarkingDivisorIdeal G).ideal V = Ideal.span {c} →
    ∃ u, AnalyticAt ℂ u z ∧ u z ≠ 0 ∧ Represents F R i j p γ q z t u := by
  intro c hV
  let _ := reduced_piece Q i
  have hW : Set.range (q z) ⊆ Set.range V.val.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨w, rfl⟩
    exact hu (Set.mem_univ w)
  let v := IsOpenImmersion.lift V.val.ι (q z) hW
  obtain ⟨S, hS, r, l, b, h, ht, hb, hv⟩ :=
    tested_route F R i j p γ q hγ hc hq V.val.ι v (IsOpenImmersion.lift_fac _ _ _)
  let a := l ≫ V.val.ι
  have hO' : ∀ x, a x ∈ O := fun x => hO (l x).property
  obtain ⟨f, hf, hq', hI, hpath⟩ := comparison_path F R i j p r a h ht
  let w := graphPoint G a
  let y := (r ≫ B₁) ≫ L₁
  let I := asIso (conormalMap (mark hr (Q.family i)) w f y hf) ≪≫ regularDiagonal G a hO'
  let E := Patch.onGraph p V m l
  obtain ⟨u, ha, hn, heq, hd⟩ := scalar_ratio F R i j p hY hZ hz r hb
    (hv.mono fun _ hw => hw.2.1) hreg a h I E V c hV l rfl
  refine ⟨u, ha, hn, ?_, ?_, ?_⟩
  · filter_upwards [hv] with y hy
    rw [← hy.2.2]
    intro x _
    exact hl (l (b y x)).property
  · filter_upwards [hv.eventually_nhds, hd] with y hy hy'
    exact hy'.mp (hy.mono fun y' hw =>
      (away_iff (P := P) j p (b y') (q y') V c hV l hw.2.2).mpr)
  filter_upwards [hv, heq, (Q i).coordinates.isOpen.eventually_mem hz] with y hy he' hy'
  intro ho hs
  let z' := q y ≫ σ
  have hz' : b y ≫ a ≫ σ = z' := by rw [← Category.assoc, hy.2.2]
  obtain ⟨u', hu', hR, hval⟩ := read_route F R i j p (γ y) hy' r a (b y) z' hO' h
    hy.1 hy.2.1 hz' f hpath hq' hf hI E
  have hw := hy.2.2.symm.trans hu'
  exact LogValue.of_ratio F R i j p (γ y) (q y) hy' u' hR hw ho (b y)
    t V hl m l hu' (u y) hV (hval.symm.trans he')

end Passage
end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
