import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetMarkPath
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetPositionReverse
import Papers.WP.Proof.AlgebraicGeometry.ActualAffineStableCechTransition

/-! The comparison arrow is determined by the original route, independently of the refinement. -/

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
variable {U V : Scheme.{0}}
    {r : U ⟶ pullback (F D.i).chart.span.right (R (F.onIndex D.i) j).span.left} {l : V ⟶ U}
    {v : V ⟶ pullback (P.family j).family.prestable.projection p}
    {f : letI := reduced_piece Q D.i
      V ⟶ (removed hr (Q.family D.i)).family.prestable.curve}
    {y : Model e} (hy : y ∈ (Q D.i).coordinates.domain)
    (z : k ⟶ pt B)
local notation "H" => cartesianStableFamily G z
local notation "d₁" => pullback.fst σ z
local notation "q₁" => pullback.snd σ z


def ByRoute (y : Model e) (z : k ⟶ pt B)
    (u : P.curve J (F.onChart D.i y) ⟶ cartesianStableFamily G z) : Prop :=
  let c := D.route R hx y ≫ V₁
  ∃ (h₁ : c ≫ M = (P J).coordinates.point (F.onChart D.i y))
    (h₂ : z ≫ p = c ≫ (E₂).right),
    u = reindexed E₂ c h₁ rfl ≫
      (cartesianStableFamilyDirectToIterated (P.family j).family p z _ h₂).hom

theorem ByRoute.unique (y : Model e) (z : k ⟶ pt B)
    {u w : P.curve J (F.onChart D.i y) ⟶ cartesianStableFamily G z}
    (h : D.ByRoute R hx p y z u) (h' : D.ByRoute R hx p y z w) : u = w := by
  obtain ⟨_,_,rfl⟩ := h
  obtain ⟨_,_,rfl⟩ := h'
  rfl

set_option maxHeartbeats 1350000 in
-- Compare both iterated pullbacks and the inverses of two reindexed span isomorphisms.
theorem Follows.by_route (h : D.Follows R p r l v f)
    (b : k ⟶ U) (hr' : b ≫ r = D.route R hx y) (hc : b ≫ r ≫ B₁ = (F D.i).point y)
    (hz : z ≫ p = (b ≫ r ≫ V₁) ≫ (E₂).right)
    (t' : (H).prestable.curve ⟶ V)
    (hv : t' ≫ v = d₁) (hl : t' ≫ l = q₁ ≫ b) :
    ∃ a : P.curve J (F.onChart D.i y) ⟶ H,
      D.ByRoute R hx p y z a ∧ (F.fixed D.i hy a).previous = t' ≫ f := by
  let _ := reduced_piece Q D.i
  obtain ⟨u,w,hu,hp,hw,hq,hf⟩ := h
  let c := b ≫ r ≫ V₁
  have h₁ : c ≫ M = (P J).coordinates.point (F.onChart D.i y) := by
    rw [show c = _ from rfl,Category.assoc,Category.assoc,← pullback.condition,
      ← Category.assoc r,← Category.assoc b,hc]
    exact (F D.i).right _ hy
  let e := cartesianStableFamilyDirectToIterated (P.family j).family p z _ hz
  let a := reindexed E₂ c h₁ rfl ≫ e.hom
  have hinv : e.hom.iso.inv = e.inv.iso.hom := by
    apply (cancel_mono e.hom.iso.hom).mp
    rw [Iso.inv_hom_id]
    exact (congrArg (fun m => m.iso.hom) e.inv_hom_id).symm
  have ht : e.inv.iso.hom ≫ pullback.snd pr (c ≫ (E₂).right) = q₁ :=
    e.inv.hom_over
  have h₂ : a.iso.inv ≫ pullback.fst (P.family J).family.prestable.projection
      ((P J).coordinates.point (F.onChart D.i y)) = (t' ≫ u) ≫ (E₂).toLeft := by
    change (e.hom.iso.inv ≫ (reindexed E₂ c h₁ rfl).iso.inv) ≫ _ = _
    rw [hinv,Category.assoc]
    apply reindexed_reverse E₂ c h₁ rfl
    · rw [Category.assoc,hp,← Category.assoc,hl,ht,Category.assoc]
    rw [cartesianStableFamilyDirectToIterated_inv_fst,Category.assoc,hu,← Category.assoc,hv]
  refine ⟨a,?_,?_⟩
  · let condition := fun (u₀ : k ⟶ (A).W) =>
      ∃ (h₁ : u₀ ≫ M = (P J).coordinates.point (F.onChart D.i y))
        (h₂ : z ≫ p = u₀ ≫ (E₂).right),
        a = reindexed E₂ u₀ h₁ rfl ≫
          (cartesianStableFamilyDirectToIterated (P.family j).family p z _ h₂).hom
    change condition (D.route R hx y ≫ V₁)
    rw [← hr',Category.assoc b]
    exact ⟨h₁,hz,rfl⟩
  change (a.iso.inv ≫ (reindexed E₁ ((F D.i).point y)
      ((F D.i).left _ hy) ((F D.i).right _ hy)).iso.inv) ≫
    pullback.fst (removed hr Q₁).family.prestable.projection
      ((Q D.i).coordinates.point y) = t' ≫ f
  rw [Category.assoc,← hf,← Category.assoc t']
  apply reindexed_reverse
  · have hh : a.iso.inv ≫ pullback.snd (P.family J).family.prestable.projection
        ((P J).coordinates.point (F.onChart D.i y)) = q₁ := a.symm.hom_over
    rw [Category.assoc,hq,← Category.assoc,hl,hh,Category.assoc,hc]
  rw [h₂,Category.assoc t' u,Category.assoc t' w,hw]

end Patch
end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
