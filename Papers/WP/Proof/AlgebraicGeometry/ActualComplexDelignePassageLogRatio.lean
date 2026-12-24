import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetMarkOriginal
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDelignePassageLog

/-! Read the analytic quotient on each nearby smooth fibre away from the markings. -/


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

variable (γ : Point (pullback (F i).chart.span.right (R (F.onIndex i) j).span.left))
    (q : Point (pullback (P.family j).family.prestable.projection p))

local notation "z₀" => q ≫ σ
local notation "H" => cartesianStableFamily G z₀

set_option maxHeartbeats 1000000 in
-- Evaluate the pulled frame and its marking equation on the same geometric point.
theorem LogValue.of_ratio [Smooth (H).prestable.projection]
    {y : Model e} (hy : y ∈ (Q i).coordinates.domain)
    (u : P.curve J (F.onChart i y) ⟶ H)
    (hR : ByRoute F R i j p γ y z₀ u)
    (hw : q = (F.fixed i hy u).point ≫ pullback.fst σ z₀)
    (ho : ¬ ∃ t, q = (q ≫ σ) ≫ (G).prestable.marks t)
    {N : Type} [CommRing N] (b : Point (pt N))
    (t : Fin (𝒜).size) (V : (𝒳).affineOpens) (hl : V.val ≤ 𝒪 t)
    (m : (K₁).over V.val ≅ SheafOfModules.unit ((𝒳).ringCatSheaf.over V.val))
    (l : pt N ⟶ V.val)
    (hu : b ≫ l ≫ V.val.ι = (F.fixed i hy u).point ≫ pullback.fst σ z₀)
    (w : ℂ) :
    let c := inclusion G V (actualOpenFrameSections m le_rfl)
      (actualOpenFrameSections ((𝒜).frame t) hl)
    (actualStableMarkingDivisorIdeal G).ideal V = Ideal.span {c} →
    atFibre G z₀ (F.fixed i hy u) ((Q i).frames 0)
      (Omega.readAt b hu (Patch.onGraph p V m l)) =
        complexPointEval b (l.appTop (V.val.topIso.inv c)) * w →
      LogValue F R i j p γ q y t w := by
  let _ := separated G
  intro c hV he
  let W := F.fixed i hy u
  have hn : (b ≫ l) ≫ V.val.ι = W.point ≫ pullback.fst σ z₀ :=
    (Category.assoc _ _ _).trans hu
  have ht : ⊤ ≤ (W.point ≫ pullback.fst σ z₀) ⁻¹ᵁ V.val := by
    rw [← hn, Scheme.Hom.comp_preimage]
    simp
  have hf : inFrame G (W.point ≫ pullback.fst σ z₀) t := fun _ h => hl (ht h)
  have hread := Omega.Reads.pull m (Patch.onGraph_reads p V m l) b hu
  refine ⟨hy, u, hR, hw, ?_⟩
  apply logFibre.of_ratio G z₀ W ((Q i).frames 0) hf hl ht m _ hread
  · intro hz
    obtain ⟨a, ha⟩ := (test G _ V ht c hV).mp hz
    exact ho ⟨a, by rw [hw]; exact ha⟩
  erw [actualMarkedOpenEvaluation_factorization _ _ ht _ hn]
  exact he

end Passage
end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
