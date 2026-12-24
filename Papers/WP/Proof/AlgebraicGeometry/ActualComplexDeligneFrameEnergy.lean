import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneFrameWide
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneSupportGerm

/-! Read the separated metric energy on nearby planes with their actual two logarithms. -/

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


namespace System

open Deligne.Split.Vanishing ArbitraryLogarithmic
local notation:max "pt " K:max => Spec (CommRingCat.of K)

variable {j : Index Y} {x : Model d}
    (S : System F (P.curve j x)) (R : P.Pairs) (hx : x ∈ (P j).coordinates.domain)
    {B : Type} [CommRing B] (p : pt B ⟶ (P.family j).base)
    (s : Model d → Point (pt B))
    (hs : ∀ᶠ y in 𝓝 x, s y ≫ p = (P j).coordinates.point y)
    (he : e = d + 1) (hY : chartAtlas Y) (hZ : chartAtlas Z)
    [Smooth (P.curve j x).prestable.projection]
    [∀ a, SmoothOfRelativeDimension d (Y a).ground]
    [∀ a, LocallyOfFiniteType (Z a).ground]
    {V : Q.Pairs} (m : Hermitian.Metric (line V 0))

local notation "base" => StableMarkedFamilyOver.family (P.family j)
local notation "G" => cartesianStableFamily base p
local notation "I" => ActualStableLogarithmicFiniteFramesArbitraryBase.size
  (actualStableLogarithmicFiniteFrames_arbitraryBase G)
local notation "D" r => System.patch S r
local notation "K" r => closedBall (0 : ℂ) (Disk.r (S.disk r))
local notation "t" r => Patch.lifted (D r) R hx p s hs
local notation "L" r => Patch.sheet (D r) R hx he hY hZ
local notation "N" r:max l:max => Patch.cross (D r) (D l) R hx he hY hZ

namespace FrameGauge

variable {S R hx p s hs he hY hZ m}
    (H : FrameGauge S R hx p s hs he hY hZ m)
    {z : ℂ}

local notation "u" => Deligne.Split.Vanishing.reading


variable [IsOpenImmersion p]
open Deligne Deligne.Symbol Moving Moving.FibreIntegral Moving.FibreIntegral.Relative

local notation "U" => familyCover S R hx he hY hZ


open Relative.Density

set_option maxHeartbeats 1800000 in
-- The two descriptions use dependent labels on the same relative covering.
theorem energy_on_planes (B₀ : ℝ) (b : TripleFrame base) (M : High G)
    (a : Seed p b M (s x)) :
    ∃ (A : Relative.Curvature (U)) (f t₁ : Relative.Field (U)) (φ : ℝ → ℝ),
      S.Framed R hx he hY hZ m A ∧ (U).Separate f A t₁ ∧
      (∀ q : ℝ, ‖q‖ ≤ B₀ → φ =ᶠ[𝓝 q] id) ∧
      ∀ᶠ y in 𝓝 x, ∃ (K₁ : Plane.Cover (Fin S.size)) (v w : Plane.Field K₁),
        (∀ i j, K₁.weight i j = restrict y ((U).weight i j)) ∧
        (∀ i z, 0 ≤ K₁.weight i i z) ∧
        (Display.full f A t₁).potential y =
          (K₁.tests.energy (A.continuous y)).height w.asTest v.asTest ∧
        ∀ i z, z ∈ tsupport (K₁.weight i i) → ∀ᶠ l in 𝓝 z,
          v.val i l = φ (H.value (main a.terms) i ((L i) (y, l))) ∧
          w.val i l = φ (H.value (other a.terms) i ((L i) (y, l))) := by
  obtain ⟨A,hA⟩ := S.nearby_curvature R hx he hY hZ m
  obtain ⟨φ,_,_,_,hm,f,t₁,hsep,hf,ht⟩ := H.wide B₀ b M a A
    (Framed.reading S R hx he hY hZ m hA)
  have hg := S.support_germ R hx he hY hZ
    (P₀ := fun i u₁ => f.val i u₁ = φ (H.value (main a.terms) i ((L i) u₁)) ∧
      t₁.val i u₁ = φ (H.value (other a.terms) i ((L i) u₁))) (fun i z hz => by
        have hl := ball_subset_closedBall (ball_subset_ball (S.disk i).small_lt.le hz)
        exact (hf i z hl).and (ht i z hl))
  refine ⟨A,f,t₁,φ,hA,hsep,hm,?_⟩
  filter_upwards [S.family_energy R hx he hY hZ f t₁ A,hg] with y hy h
  obtain ⟨K₁,v,w,hw,hn,hv,hw',he'⟩ := hy
  refine ⟨K₁,v,w,hw,hn,he',?_⟩
  intro i z hz
  rw [hw] at hz
  rw [hv,hw']
  exact ((continuous_const.prodMk continuous_id).tendsto z).eventually (h i z hz)

end FrameGauge
end System
end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
