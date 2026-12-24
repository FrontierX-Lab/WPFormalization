import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetMarkShrink
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneMovingAdjunction
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetSectionOpen

/-! Shrink jointly around the old section, keeping the marked-family comparison. -/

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

def Tested (m : pt N ⟶ (Q.family D.i).base) : Prop :=
  letI := reduced_piece Q D.i
  ∀ {V : Scheme.{0}} (q : V ⟶ pt N) (b : pt N ⟶ V)
    (f : V ⟶ (removed hr Q₁).family.prestable.curve)
    [IsClosedImmersion b] (_ : b ≫ q = 𝟙 _)
    (_ : IsPullback f q (removed hr Q₁).family.prestable.projection m)
    (h : b ≫ f = m ≫ mark hr Q₁), IsIso (conormalMap (mark hr Q₁) b f m h)

variable [IsOpenImmersion p]
set_option maxHeartbeats 1300000 in
-- Unfold both comparison charts and the removed family over a common base.
theorem tested_lift {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) D.disk.r)
    {W : Scheme.{0}} (w : W ⟶ pullback pr p) [IsOpenImmersion w]
    (a : Point W) (ha : a ≫ w = (t) (D.a z)) :
    ∃ (N : Type) (_ : CommRing N) (r : pt N ⟶ pullback L M)
      (l : pt N ⟶ W) (b : Model e → Point (pt N)),
      r ≫ D.place R = (l ≫ w) ≫ ρ ∧ D.Tested ((r ≫ B₁) ≫ L₁) ∧
      AnalyticPoints b (D.a z) ∧ ∀ᶠ v in 𝓝 (D.a z),
        b v ≫ (r ≫ B₁) = (F D.i).point v ∧ b v ≫ (l ≫ w) = (t) v := by
  let _ := reduced_piece Q D.i
  let _ := (Q D.i).affine
  let _ : IsAffine (removed hr Q₁).base := (Q D.i).affine
  let q := (removed hr Q₁).family.prestable.projection
  let τ := mark hr Q₁
  have hc : τ ≫ q = 𝟙 _ := mark_base hr Q₁
  let _ := (removed hr Q₁).family.prestable.proper
  let _ : IsClosedImmersion (τ ≫ q) := by rw [hc]; infer_instance
  let _ : IsClosedImmersion τ := IsClosedImmersion.of_comp _ q
  obtain ⟨U,hU,r,l,b,hr,hb,he⟩ := D.refine_lift R hx p s hs hz w a ha
  let c := IsLocalRing.closedPoint ℂ
  let m := (r ≫ B₁) ≫ L₁
  obtain ⟨T,hT,H⟩ := comparison_open q τ hc (m (b (D.a z) c))
  obtain ⟨S,hS,u,d,hu,hd,hy⟩ := LocalRead.shrink_spec hb (m ⁻¹ᵁ T) hT
  refine ⟨S,hS,u ≫ r,u ≫ l,d,?_,?_,hd,?_⟩
  · simp only [Category.assoc,hr]
  · intro V q' v f _ hv hf h
    apply H q' v f _ hv hf h
    simp only [Category.assoc]
    rintro _ ⟨x,rfl⟩
    exact hu (Set.mem_range_self x)
  filter_upwards [he,hy] with v hv hv'
  rw [Category.assoc u, Category.assoc u, ← Category.assoc, hv', ← Category.assoc (d v), hv']
  exact hv.2

end Patch
end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
