import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetMarkUnitPath
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetMarkFrame
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneFrameReading
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneMarkTestInclusion

/-! Choose the original finite logarithmic frame with the comparison path attached. -/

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


namespace Patch

variable {j : Index Y} {x : Model d}
    (D : Patch F (P.curve j x)) (R : P.Pairs) (hx : x ∈ (P j).coordinates.domain)

local notation "J" => F.onIndex D.i
local notation "A" => R J j

local notation:max "pt " B:max => Spec (CommRingCat.of B)
variable {B : Type} [CommRing B] (p : pt B ⟶ (P.family j).base)
    (s : Model d → Point (pt B))
    (hs : ∀ᶠ y in 𝓝 x, s y ≫ p = (P j).coordinates.point y)
local notation "pr" => PointedPrestableFamily.projection
  (StableMarkedCurveFamily.prestable (StableMarkedFamilyOver.family (P.family j)))
local notation "t" => lifted D R hx p s hs

local notation "C₀" => Pieces.curve P j x
local notation "G" => cartesianStableFamily (StableMarkedFamilyOver.family (P.family j)) p

open Deligne.MarkTest


local notation "L" => MarkedChartSpan.right (ComparisonChart.span (Landing.chart (F D.i)))
local notation "M" => MarkedChartSpan.left (Pair.span A)
local notation "B₁" => pullback.fst L M
local notation "V₁" => pullback.snd L M

open Vertical Position
local notation "E₁" => ComparisonChart.span (Landing.chart (F D.i))
local notation "E₂" => Pair.span A
local notation "σ" => pullback.snd pr p
local notation "ρ" => pullback.fst pr p


open WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison
open WP.Geometry.SectionConormal.BaseChange WP.Geometry.IntrinsicConormalMatching.Coherence
open Deligne.Adjunction

local notation "Q₁" => Pieces.family Q D.i
local notation "L₁" => MarkedChartSpan.left E₁

variable {N : Type} [CommRing N]


open WP.Geometry.ModuleHomSheaf.UnitPullback
local notation "Pbk" => Scheme.Modules.pullback
local notation "K₁" => actualStableCanonicalModuleLine_arbitraryBase G

variable [Smooth (P.curve j x).prestable.projection] [IsOpenImmersion p]

variable (U : (pullback (P.family j).family.prestable.projection p).affineOpens)
    (c : Γ(pullback (P.family j).family.prestable.projection p, U.val))
    (hc : (actualStableMarkingDivisorIdeal
      (cartesianStableFamily (P.family j).family p)).ideal U = Ideal.span {c})

local notation "f₀" => Patch.markValue D R hx p s hs U c

variable [Smooth (cartesianStableFamily (P.family j).family p).prestable.projection]

open Deligne.Split.Vanishing ArbitraryLogarithmic

local notation "𝒜" => actualStableLogarithmicFiniteFrames_arbitraryBase G
local notation "𝒳" => PointedPrestableFamily.curve
  (StableMarkedCurveFamily.prestable G)
local notation "𝒪" => charts G

def chartedAt (i : Fin (𝒜).size) (z : ℂ) (u : Model e → ℂ) : Prop :=
  ∃ (V : (𝒳).affineOpens) (hl : V.val ≤ 𝒪 i)
    (m : (K₁).over V.val ≅ SheafOfModules.unit ((𝒳).ringCatSheaf.over V.val)),
    let d := inclusion G V (actualOpenFrameSections m le_rfl)
      (actualOpenFrameSections ((𝒜).frame i) hl)
    ⊤ ≤ (t) (D.a z) ⁻¹ᵁ V.val ∧
    (actualStableMarkingDivisorIdeal G).ideal V = Ideal.span {d} ∧
    D.Along R hx p s hs V d m z u ∧
    ∀ᶠ v in 𝓝 (D.a z), ∃ᶠ y in 𝓝 v, D.markValue R hx p s hs V d y ≠ 0

omit [Smooth (P.curve j x).prestable.projection] [IsOpenImmersion p] in
theorem chartedAt.quotient {i : Fin (𝒜).size} {z : ℂ} {u : Model e → ℂ}
    (h : D.chartedAt R hx p s hs i z u) : D.quotientAt R hx p s hs i z u := by
  obtain ⟨V,hl,m,hu,hd,ha,hv⟩ := h
  exact ⟨V,hl,m,hu,hd,Along.realized D R hx p s hs V _ ha,hv⟩

set_option maxHeartbeats 1900000 in
-- A single affine subopen cuts the original ideal and carries both chosen frames.
theorem charted_exists (he : e = d + 1) (hY : chartAtlas Y) (hZ : chartAtlas Z)
    {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) D.disk.r)
    (hi : ∀ i, D.disk.point z = (C₀).prestable.marks i → z = 0)
    (i : Fin (𝒜).size) (hv : inFrame G ((t) (D.a z)) i) :
    ∃ u, AnalyticAt ℂ u (D.a z) ∧ u (D.a z) ≠ 0 ∧ D.chartedAt R hx p s hs i z u := by
  let y := (t) (D.a z) (IsLocalRing.closedPoint ℂ)
  obtain ⟨W,hw,⟨e⟩⟩ := actualStableCanonicalModuleLine_rankOneFrames_arbitraryBase G y
  have h : y ∈ W ⊓ 𝒪 i := ⟨hw,hv (Set.mem_univ _)⟩
  obtain ⟨V,ht,hle,hc⟩ := exists_cut G h
  have hu : ⊤ ≤ (t) (D.a z) ⁻¹ᵁ V.val := by
    intro a _
    rw [Subsingleton.elim a (IsLocalRing.closedPoint ℂ)]
    exact ht
  let m := actualOpenFrame_restrict (hle.trans inf_le_left) (actualOpenFrame_ofScheme e)
  let hl := hle.trans inf_le_right
  let d := inclusion G V (actualOpenFrameSections m le_rfl)
    (actualOpenFrameSections ((𝒜).frame i) hl)
  have hd : (actualStableMarkingDivisorIdeal G).ideal V = Ideal.span {d} := hc _ _
  obtain ⟨u,ha,hn,hr,hd'⟩ := D.unit_path R hx p s hs V d hd he hY hZ hz hu hi m
  exact ⟨u,ha,hn,V,hl,m,hu,hd,hr,hd'⟩

end Patch
end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
