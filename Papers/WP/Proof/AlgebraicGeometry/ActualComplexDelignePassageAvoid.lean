import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneWindowIff
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDelignePassageOpen

/-! All identifications on a product neighbourhood of a node miss the determinant sites. -/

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
    (i : Index Z) (j : Index Y) {x : Model d}

local notation "J" => F.onIndex i
local notation "A" => R J j

local notation "L" => MarkedChartSpan.right (ComparisonChart.span (Landing.chart (F i)))
local notation "M" => MarkedChartSpan.left (Pair.span A)
local notation "B" => pullback.fst L M
local notation "V" => pullback.snd L M

local notation "N" => MarkedChartSpan.right (Pair.span A)
local notation "G" => StableMarkedFamilyOver.family (P.family j)

local notation "o" => IsLocalRing.closedPoint ℂ

open Deligne Deligne.Symbol Moving

variable {x₀ : Model d} {k₀ : DetFrames P} {W : NormalWindow k₀ j}
    {R₀ : Type} [CommRing R₀] {D : Symbol.Germ R₀ (k₀ j) (P j).coordinates x₀}

include R in
theorem avoid {y : Model e} (hy : y ∈ (Q i).coordinates.domain)
    (hn : ¬ F.regularPoint i y hy)
    (hx : x ∈ (P j).coordinates.domain) (hW : Evaluation.Realizes D W) (hw : x ∈ W.domain) :
    ∀ᶠ z : Model e × Model d in 𝓝 (y,x), ∀ (hu : z.1 ∈ (Q i).coordinates.domain)
      (_ : z.2 ∈ (P j).coordinates.domain) (hv : z.2 ∈ W.domain)
      (a : P.curve J (F.onChart i z.1) ⟶ P.curve j z.2),
      (F.fixed i hu a).point ∉ System.windowSites hv := by
  have h := near_open F R i j hy hx (System.windowOpen D) (by
    intro w hb hc
    obtain ⟨a,ha⟩ := evaluate F R i j hy hb hc
    rw [← ha,System.window_iff D hr hW hx hw (F.fixed i hy a).section_eq]
    exact fun hs => hn (F.regular_from_target i hy a
      (System.window_smooth hw (hW.geometric x hw) hs)))
  filter_upwards [h] with z hz hu ht hv a
  obtain ⟨w,hb,hc,he⟩ := represent F R i j hu ht a
  rw [← System.window_iff D hr hW ht hv (F.fixed i hu a).section_eq,← he]
  exact hz w hb hc

end Passage
end Fibre
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
