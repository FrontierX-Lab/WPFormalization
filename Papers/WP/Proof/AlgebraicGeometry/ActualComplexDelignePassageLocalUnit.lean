import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetMarkQuotientPath
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDelignePassageUnit

/-! A local analytic frame at every regular point of the forgetful map. -/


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


open SmoothingDensity ArbitraryLogarithmic

theorem local_unit
    (hγ : letI := (A).affine
          letI := (P J).affine
          AnalyticPoints γ z)
    (hc : ∀ᶠ y in 𝓝 z, γ y ≫ B₁ = (F i).point y)
    (hq : ∀ᶠ y in 𝓝 z, γ y ≫ place F R i j = q y ≫ ρ)
    (hY : chartAtlas Y) (hZ : chartAtlas Z)
    (hz : z ∈ (Q i).coordinates.domain) (hreg : F.regularPoint i z hz)
    (t : Fin (𝒜).size) (ht : inFrame G (q z) t) :
    ∃ u, AnalyticAt ℂ u z ∧ u z ≠ 0 ∧ Represents F R i j p γ q z t u := by
  let _ := (G).prestable.lfp
  let O := (G).prestable.projection.smoothLocus
  let _ : Smooth (O.ι ≫ (G).prestable.projection) := smoothLocus_openRestriction_smooth _
  let y := q z (IsLocalRing.closedPoint ℂ)
  obtain ⟨W, hw, ⟨e⟩⟩ := actualStableCanonicalModuleLine_rankOneFrames_arbitraryBase G y
  have hs : y ∈ O :=
    target_smooth F R i j p hz hreg (γ z) (q z) hc.self_of_nhds hq.self_of_nhds
  have h : y ∈ W ⊓ (𝒪 t ⊓ O) := ⟨hw, ht (Set.mem_univ _), hs⟩
  obtain ⟨V, hm, hle, hc'⟩ := exists_cut G h
  have hu : ⊤ ≤ q z ⁻¹ᵁ V.val := by
    intro a _
    rw [Subsingleton.elim a (IsLocalRing.closedPoint ℂ)]
    exact hm
  let m := actualOpenFrame_restrict (hle.trans inf_le_left) (actualOpenFrame_ofScheme e)
  let hl := (hle.trans inf_le_right).trans inf_le_left
  let hO := (hle.trans inf_le_right).trans inf_le_right
  exact unit_on F R i j p γ q hγ hc hq hY hZ hz hreg t V hl hO m hu (hc' _ _)

end Passage
end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
