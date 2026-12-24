import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetMarkCover
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneFrameAnalytic

/-! Simultaneous regularity of readings in every frame valid at a nearby point. -/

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


open Deligne.Split.Vanishing ArbitraryLogarithmic
local notation "𝒜" => actualStableLogarithmicFiniteFrames_arbitraryBase G
local notation "𝒳" => PointedPrestableFamily.curve
  (StableMarkedCurveFamily.prestable G)
local notation "𝒪" => charts G

omit [Smooth (P.curve j x).prestable.projection] in
theorem open_readings {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) D.disk.r) :
    ∀ᶠ v in 𝓝 (D.a z), ∀ U : (𝒳).Opens, ⊤ ≤ (t) v ⁻¹ᵁ U →
      (∀ᶠ w in 𝓝 v, ⊤ ≤ (t) w ⁻¹ᵁ U) ∧
      ∀ c : Γ(𝒳,U), AnalyticAt ℂ (fun w => reading U c ((t) w)) v := by
  let _ := (A).affine
  let _ := (P J).affine
  have h₀ := D.lifted_near R hx p s hs hz
  filter_upwards [eventually_eventually_nhds.mpr (D.route_analytic R hx hz),
    eventually_eventually_nhds.mpr h₀] with v hv h₁
  intro U hu
  have hs' : Set.range ((t) v) ⊆ Set.range U.ι := by
    rw [U.range_ι]
    rintro _ ⟨a,rfl⟩
    exact hu (Set.mem_univ a)
  let a := IsOpenImmersion.lift U.ι ((t) v) hs'
  have ha : a ≫ U.ι ≫ ρ = D.observed R hx v := by
    rw [← Category.assoc, show a ≫ U.ι = _ from IsOpenImmersion.lift_fac _ _ _]
    exact h₁.self_of_nhds.1
  obtain ⟨W,hW,l,r,b,hl,hb,hw⟩ := Position.immersed_lift (D.place R) (𝟙 _) (U.ι ≫ ρ)
    hv (Eventually.of_forall fun _ => ⟨_,(Category.comp_id _).symm⟩)
    a (by rw [Category.comp_id]; exact ha.symm)
  rw [Category.comp_id] at hl
  have he : ∀ᶠ w in 𝓝 v, (t) w = (b w ≫ r) ≫ U.ι := by
    filter_upwards [hw,h₁] with w hw' ht
    apply (cancel_mono ρ).mp
    rw [ht.1,Category.assoc, Category.assoc,← hl,← Category.assoc,hw']
    rfl
  have ho : ∀ᶠ w in 𝓝 v, ⊤ ≤ (t) w ⁻¹ᵁ U := by
    filter_upwards [he] with w h
    rw [h]
    simp
  refine ⟨ho,fun c => ?_⟩
  apply ((hb.comp r).self_of_nhds (U.topIso.inv c)).congr
  filter_upwards [he,ho] with w h h'
  rw [reading_eq c h',actualMarkedOpenEvaluation_factorization _ _ _ _ h.symm]
  rfl

end Patch
end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
