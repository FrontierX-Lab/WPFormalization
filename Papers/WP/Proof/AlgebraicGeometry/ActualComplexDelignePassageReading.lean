import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetMarkReadRoute
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDelignePassageSpecialize
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneRegularEvaluation

/-! Recover a regular scalar at a nearby smooth fibre with its prescribed comparison. -/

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

variable (γ : k ⟶ pullback (F i).chart.span.right (R (F.onIndex i) j).span.left)

local notation "Q₁" => Pieces.family Q i
local notation "L₁" => MarkedChartSpan.left E₁
open Deligne.Adjunction

variable {N : Type} [CommRing N] {y : Model e} (hy : y ∈ (Q i).coordinates.domain)
    (r : pt N ⟶ pullback (F i).chart.span.right (R (F.onIndex i) j).span.left)
    (a : pt N ⟶ pullback (P.family j).family.prestable.projection p)
    (b : k ⟶ pt N)
    (z : k ⟶ pt B)
local notation "H" => cartesianStableFamily G z
local notation "d₁" => pullback.fst σ z
local notation "q₁" => pullback.snd σ z
local notation "π" => pullback.snd σ (a ≫ σ)
local notation "δ" => pullback.fst σ (a ≫ σ)
local notation "w" => graphPoint G a
local notation "m₀" => (r ≫ B₁) ≫ L₁

open WP.Geometry.ModuleHomSheaf.UnitPullback WP.Geometry.SectionConormal
open WP.Geometry.SectionConormal.Comparison
local notation "Pbk" => Scheme.Modules.pullback
local notation "K₁" => actualStableCanonicalModuleLine_arbitraryBase G

set_option maxHeartbeats 1250000 in
-- Pull the original contraction and both span comparisons along the chosen complex point.
theorem read_route [Smooth (H).prestable.projection]
    {O : (G).prestable.curve.Opens} [Smooth (O.ι ≫ (G).prestable.projection)]
    (hO : ∀ y, a y ∈ O) (ha : r ≫ place F R i j = a ≫ ρ)
    (hr' : b ≫ r = γ)
    (hc : b ≫ r ≫ B₁ = (F i).point y)
    (hz : b ≫ a ≫ σ = z)
    (f : letI := reduced_piece Q i
      pullback σ (a ≫ σ) ⟶ (removed hr Q₁).family.prestable.curve)
    (h : Follows F R i j p r π δ f)
    (hf : letI := reduced_piece Q i
      IsPullback f π (removed hr Q₁).family.prestable.projection m₀)
    (he : letI := reduced_piece Q i
      w ≫ f = m₀ ≫ mark hr Q₁)
    (hi : letI := reduced_piece Q i
      IsIso (conormalMap (mark hr Q₁) w f m₀ he))
    (E : (Pbk a).obj K₁ ≅ unit (pt N)) :
    letI := reduced_piece Q i
    letI := hi
    let I := asIso (conormalMap (mark hr Q₁) w f m₀ he) ≪≫ regularDiagonal G a hO
    ∃ (u : P.curve J (F.onChart i y) ⟶ H)
      (hv : b ≫ a = (F.fixed i hy u).point ≫ d₁),
      ByRoute F R i j p γ y z u ∧
      complexPointEval b (LocalRead.scalar (hr := hr) i m₀ a I E) =
        atFibre G z (F.fixed i hy u) ((Q i).frames 0) (Omega.readAt b hv E) := by
  let _ := reduced_piece Q i
  obtain ⟨u, l, hu, hl, hp, hj, hq, hv⟩ :=
    specialize_route F R i j p γ hy r a b z ha hr' hc hz f h hf he
  let W := F.fixed i hy u
  have hm : b ≫ m₀ = W.x := by
    rw [← Category.assoc b, hc]
    exact (F i).left _ hy
  let _ : IsIso (conormalMap (mark hr W.A) w f m₀ he) := hi
  exact ⟨u, hv, hu, regular_compare_diagonal G z W ((Q i).frames 0) a hO b
    m₀ f he l hq hj.symm hm hv E hl hp⟩

end Passage
end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
