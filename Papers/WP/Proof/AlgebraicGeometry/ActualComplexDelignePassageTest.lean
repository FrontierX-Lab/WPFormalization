import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetMarkFollow
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDelignePassageRefine

/-! Uniform conormal comparison on an affine refinement of the passage. -/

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

open WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison
open WP.Geometry.SectionConormal.BaseChange WP.Geometry.IntrinsicConormalMatching.Coherence
open Deligne.Adjunction

local notation "Q₁" => Pieces.family Q i
local notation "L₁" => MarkedChartSpan.left E₁

variable {N : Type} [CommRing N]

def Tested (m : pt N ⟶ (Q.family i).base) : Prop :=
  letI := reduced_piece Q i
  ∀ {V : Scheme.{0}} (q : V ⟶ pt N) (b : pt N ⟶ V)
    (f : V ⟶ (removed hr Q₁).family.prestable.curve)
    [IsClosedImmersion b] (_ : b ≫ q = 𝟙 _)
    (_ : IsPullback f q (removed hr Q₁).family.prestable.projection m)
    (h : b ≫ f = m ≫ mark hr Q₁), IsIso (conormalMap (mark hr Q₁) b f m h)

variable [IsOpenImmersion p]
    {z : Model e} (γ : Model e → Point
      (pullback (F i).chart.span.right (R (F.onIndex i) j).span.left))
    (q : Model e → Point (pullback (P.family j).family.prestable.projection p))

set_option maxHeartbeats 1300000 in
-- Unfold both comparison charts and the removed family over a common base.
theorem tested_route
    (hγ : letI := (A).affine
          letI := (P J).affine
          AnalyticPoints γ z)
    (hc' : ∀ᶠ y in 𝓝 z, γ y ≫ B₁ = (F i).point y)
    (hq : ∀ᶠ y in 𝓝 z, γ y ≫ place F R i j = q y ≫ ρ)
    {W : Scheme.{0}} (w : W ⟶ pullback pr p) [IsOpenImmersion w]
    (a : Point W) (ha : a ≫ w = q z) :
    ∃ (N : Type) (_ : CommRing N) (r : pt N ⟶ pullback L M)
      (l : pt N ⟶ W) (b : Model e → Point (pt N)),
      r ≫ place F R i j = (l ≫ w) ≫ ρ ∧ Tested (hr := hr) (Q := Q) i ((r ≫ B₁) ≫ L₁) ∧
      AnalyticPoints b z ∧ ∀ᶠ v in 𝓝 z,
        b v ≫ r = γ v ∧ b v ≫ (r ≫ B₁) = (F i).point v ∧ b v ≫ (l ≫ w) = q v := by
  let _ := reduced_piece Q i
  let _ := (Q i).affine
  let _ : IsAffine (removed hr Q₁).base := (Q i).affine
  let q'₀ := (removed hr Q₁).family.prestable.projection
  let τ := mark hr Q₁
  have hc : τ ≫ q'₀ = 𝟙 _ := mark_base hr Q₁
  let _ := (removed hr Q₁).family.prestable.proper
  let _ : IsClosedImmersion (τ ≫ q'₀) := by rw [hc]; infer_instance
  let _ : IsClosedImmersion τ := IsClosedImmersion.of_comp _ q'₀
  obtain ⟨U, hU, r, l, b, hr, hb, he⟩ := refine_lift F R i j p γ q hγ hc' hq w a ha
  let c := IsLocalRing.closedPoint ℂ
  let m := (r ≫ B₁) ≫ L₁
  obtain ⟨T, hT, H⟩ := comparison_open q'₀ τ hc (m (b z c))
  obtain ⟨S, hS, u, d, hu, hd, hy⟩ := LocalRead.shrink_spec hb (m ⁻¹ᵁ T) hT
  refine ⟨S, hS, u ≫ r, u ≫ l, d, ?_, ?_, hd, ?_⟩
  · simp only [Category.assoc, hr]
  · intro V q' v f _ hv hf h
    apply H q' v f _ hv hf h
    simp only [Category.assoc]
    rintro _ ⟨x, rfl⟩
    exact hu (Set.mem_range_self x)
  filter_upwards [he, hy] with v hv hv'
  rw [Category.assoc u, Category.assoc u, ← Category.assoc (d v) u r, hv',
    ← Category.assoc (d v) u, hv', ← Category.assoc (d v) u, hv']
  exact hv

end Passage
end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
