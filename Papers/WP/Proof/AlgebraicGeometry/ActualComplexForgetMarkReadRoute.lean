import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetMarkSpecializeRoute
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetFreshDiagonal
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetMarkQuotientPath

/-! Identify the scalar on the moving comparison chart with the true fibre reading. -/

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



local notation "Q₁" => Pieces.family Q D.i
local notation "L₁" => MarkedChartSpan.left E₁
open Deligne.Adjunction

variable {N : Type} [CommRing N] {y : Model e} (hy : y ∈ (Q D.i).coordinates.domain)
    (r : pt N ⟶ pullback (F D.i).chart.span.right (R (F.onIndex D.i) j).span.left)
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
variable [Smooth (cartesianStableFamily (P.family j).family p).prestable.projection]

set_option maxHeartbeats 1250000 in
-- Pull the original contraction and both span comparisons along the chosen complex point.
theorem read_route (ha : r ≫ D.place R = a ≫ ρ)
    (hr' : b ≫ r = D.route R hx y)
    (hc : b ≫ r ≫ B₁ = (F D.i).point y)
    (hz : b ≫ a ≫ σ = z)
    (f : letI := reduced_piece Q D.i
      pullback σ (a ≫ σ) ⟶ (removed hr Q₁).family.prestable.curve)
    (h : D.Follows R p r π δ f)
    (hf : letI := reduced_piece Q D.i
      IsPullback f π (removed hr Q₁).family.prestable.projection m₀)
    (he : letI := reduced_piece Q D.i
      w ≫ f = m₀ ≫ mark hr Q₁)
    (hi : letI := reduced_piece Q D.i
      IsIso (conormalMap (mark hr Q₁) w f m₀ he))
    (E : (Pbk a).obj K₁ ≅ unit (pt N)) :
    letI := reduced_piece Q D.i
    letI := hi
    let I := asIso (conormalMap (mark hr Q₁) w f m₀ he) ≪≫ diagonalAdjunction G a
    ∃ (u : P.curve J (F.onChart D.i y) ⟶ H)
      (hv : b ≫ a = (F.fixed D.i hy u).point ≫ d₁),
      D.ByRoute R hx p y z u ∧
      complexPointEval b (LocalRead.scalar (hr := hr) D.i m₀ a I E) =
        atFamily G z (F.fixed D.i hy u) ((Q D.i).frames 0) (Omega.readAt b hv E) := by
  let _ := reduced_piece Q D.i
  obtain ⟨u,l,hu,hl,hp,hj,hq,hv⟩ :=
    D.specialize_route R hx p hy r a b z ha hr' hc hz f h hf he
  let W := F.fixed D.i hy u
  have hm : b ≫ m₀ = W.x := by
    rw [← Category.assoc b,hc]
    exact (F D.i).left _ hy
  let _ : IsIso (conormalMap (mark hr W.A) w f m₀ he) := hi
  exact ⟨u,hv,hu,compare_diagonal G z W ((Q D.i).frames 0) a b m₀ f he l hq hj.symm hm hv E hl hp⟩

end Patch
end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
