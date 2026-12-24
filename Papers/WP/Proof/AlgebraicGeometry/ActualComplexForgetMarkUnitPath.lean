import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetMarkAlong
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetMarkFollow
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetMarkComparisonPath
/-! Construct the nonvanishing graph quotient of the genuine contraction and marking sections. -/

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

set_option maxHeartbeats 2100000 in
-- The graph, its conormal and the two universal family projections share one affine source.
include hc in
theorem unit_path (he : e = d + 1) (hY : chartAtlas Y) (hZ : chartAtlas Z)
    {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) D.disk.r)
    (hu : ⊤ ≤ (t) (D.a z) ⁻¹ᵁ U.val)
    (hi : ∀ i, D.disk.point z = (C₀).prestable.marks i → z = 0)
    (m : (K₁).over U.val ≅ SheafOfModules.unit ((G).prestable.curve.ringCatSheaf.over U.val)) :
    ∃ u : Model e → ℂ, AnalyticAt ℂ u (D.a z) ∧ u (D.a z) ≠ 0 ∧
      D.Along R hx p s hs U c m z u ∧
      ∀ᶠ v in 𝓝 (D.a z), ∃ᶠ y in 𝓝 v, (f₀) y ≠ 0 := by
  let _ := reduced_piece Q D.i
  have hW : Set.range ((t) (D.a z)) ⊆ Set.range U.val.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨w,rfl⟩
    exact hu (Set.mem_univ w)
  let v := IsOpenImmersion.lift U.val.ι ((t) (D.a z)) hW
  obtain ⟨S,hS,r,l,b,h,ht,hb,hv⟩ :=
    D.tested_route R hx p s hs hz U.val.ι v (IsOpenImmersion.lift_fac _ _ _)
  let a := l ≫ U.val.ι
  obtain ⟨f,hf,hq,hI,hpath⟩ := D.comparison_path R p r a h ht
  let w := graphPoint G a
  let y := (r ≫ B₁) ≫ L₁
  let I := asIso (conormalMap (mark hr Q₁) w f y hf) ≪≫ diagonalAdjunction G a
  let E := onGraph p U m l
  obtain ⟨u,ha,hn,heq,hd⟩ := D.scalar_ratio R hx p s hs U c hc he hY hZ hz hu hi
    (r ≫ B₁) a I E b hb (hv.mono fun _ hw => hw.2.1)
  refine ⟨u,ha,hn,⟨S,hS,r,l,b,f,hf,hq,hI,hpath,h,hb,?_⟩,hd⟩
  filter_upwards [hv,heq] with t' hj hj'
  exact ⟨hj.1,hj.2.1,hj.2.2,hj'⟩

end Patch
end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
