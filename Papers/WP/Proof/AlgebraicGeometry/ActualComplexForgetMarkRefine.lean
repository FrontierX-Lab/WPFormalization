import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetMarkUnit
/-! Read the chosen graph in any prescribed affine refinement of the old curve. -/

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
local notation "u" => fibreMap p s hs
open Deligne.MarkTest
variable [IsOpenImmersion p]

local notation "L" => MarkedChartSpan.right (ComparisonChart.span (Landing.chart (F D.i)))
local notation "M" => MarkedChartSpan.left (Pair.span A)
local notation "B₁" => pullback.fst L M
local notation "V₁" => pullback.snd L M

theorem refine_lift {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) D.disk.r)
    {W : Scheme.{0}} (w : W ⟶ pullback pr p) [IsOpenImmersion w]
    (a : Point W) (ha : a ≫ w = (t) (D.a z)) :
    ∃ (U : Scheme.{0}) (_ : IsAffine U) (r : U ⟶ pullback L M)
      (l : U ⟶ W) (b : Model e → Point U),
      r ≫ D.place R = l ≫ w ≫ pullback.fst pr p ∧
      AnalyticPoints b (D.a z) ∧
      ∀ᶠ v in 𝓝 (D.a z), b v ≫ r = D.route R hx v ∧
        b v ≫ r ≫ B₁ = (F D.i).point v ∧ b v ≫ l ≫ w = (t) v := by
  let _ := (A).affine
  let _ := (P J).affine
  have ht := D.lifted_near R hx p s hs hz
  let f := pullback.fst pr p
  have hh : a ≫ w ≫ f = D.observed R hx (D.a z) := by
    rw [← Category.assoc, ha]
    exact ht.self_of_nhds.1
  obtain ⟨U, hU, r, l, b, hr, hb, he⟩ := Position.immersed_lift (D.place R) (𝟙 _)
    (w ≫ f) (D.route_analytic R hx hz) (Eventually.of_forall fun _ =>
      ⟨_, (Category.comp_id _).symm⟩) a (by rw [Category.comp_id]; exact hh.symm)
  rw [Category.comp_id] at hr
  refine ⟨U, hU, r, l, b, hr, hb, ?_⟩
  filter_upwards [he, ht, D.passage R hx hz] with v hv hv' hl
  refine ⟨hv, ?_, ?_⟩
  · rw [← Category.assoc, hv]
    exact (D.route_spec R hx hl.1).1
  · apply (cancel_mono f).mp
    rw [Category.assoc, Category.assoc, ← hr, ← Category.assoc, hv]
    exact hv'.1.symm

end Patch
end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
