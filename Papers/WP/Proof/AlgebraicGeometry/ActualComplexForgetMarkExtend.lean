import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetMarkDense

/-! Extend frame transitions across all collisions by the same punctured limit. -/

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

variable [IsOpenImmersion p]


open Deligne.Split.Vanishing ArbitraryLogarithmic
local notation "𝒜" => actualStableLogarithmicFiniteFrames_arbitraryBase G
local notation "𝒳" => PointedPrestableFamily.curve
  (StableMarkedCurveFamily.prestable G)
local notation "𝒪" => charts G

local notation "𝒟" => awaySet D R hx p s hs
local notation "A₀" => extendAway D R hx p s hs

theorem extend_turn {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) D.disk.r)
    {i : Fin (𝒜).size} (hi : inFrame G ((t) (D.a z)) i)
    (hd : ∀ᶠ v in 𝓝 (D.a z), (𝓝[𝒟] v).NeBot)
    (f : Fin (𝒜).size → Model e → ℂ)
    (hw : ∀ᶠ v in 𝓝 (D.a z), v ∈ 𝒟 → ∀ l, inFrame G ((t) v) l →
      f l v = turn G i l ((t) v) * f i v)
    {b : Model e → ℂ} (hb : AnalyticAt ℂ b (D.a z))
    (he : ∀ᶠ v in 𝓝 (D.a z), v ∈ 𝒟 → b v = f i v) :
    ∀ᶠ v in 𝓝 (D.a z), ∀ l, inFrame G ((t) v) l →
      (A₀) (f l) v = turn G i l ((t) v) * (A₀) (f i) v := by
  have h₀ := D.extend_away R hx p s hs hd hb he
  filter_upwards [D.open_readings R hx p s hs hz,D.near_frame R hx p s hs hz hi,
    hb.eventually_analyticAt,h₀,hd,eventually_eventually_nhds.mpr (hw.and he)]
    with v hv h₁ h₂ h₃ h₄ h₅
  intro l hl
  rw [show (A₀) (f i) v = b v from h₃]
  obtain ⟨ho,ha⟩ := hv _ (h₁.both hl)
  have ht : AnalyticAt ℂ (fun w => turn G i l ((t) w)) v := ha _
  have ht' := (ht.mul h₂).continuousAt.continuousWithinAt (s := 𝒟)
  apply Filter.Tendsto.limUnder_eq
  apply ht'.tendsto.congr'
  apply eventually_nhdsWithin_iff.mpr
  filter_upwards [ho,h₅] with w hw' he'
  intro hm
  exact (congrArg (turn G i l ((t) w) * ·) (he'.2 hm)).trans
    (he'.1 hm l (fun _ h => (hw' h).2)).symm

end Patch
end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
