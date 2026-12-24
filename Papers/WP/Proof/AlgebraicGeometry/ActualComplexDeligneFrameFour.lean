import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneFrameClip
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneFrameShape
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneTracksFormula

/-! Uniformly realize the two signed divisor pairs and their actual relative height. -/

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


open Plane Relative.Density

local notation "C₀" => Pieces.curve P j x
local notation "W₀" i => Relative.Cover.weight (U) i i

set_option maxHeartbeats 2000000 in
-- The two fields, the metric representative and the plane test module depend on one cover.
theorem shaped_energy (B₀ : ℝ) (b : TripleFrame base) (M : High G) (a : Seed p b M (s x))
    {n₁ n₂ n₃ n₄ : ℕ}
    {A₁ : Cut (C₀) 3 n₁} {A₂ : Cut (C₀) 2 n₂} {A₃ : Cut (C₀) 3 n₃} {A₄ : Cut (C₀) 2 n₄}
    {L₁ : Labels S A₁} {L₂ : Labels S A₂} {L₃ : Labels S A₃} {L₄ : Labels S A₄}
    (J₁ : Tracks L₁ x (H.coefficient (main a.terms).cubic))
    (J₂ : Tracks L₂ x (H.coefficient (main a.terms).quad))
    (J₃ : Tracks L₃ x (H.coefficient (other a.terms).cubic))
    (J₄ : Tracks L₄ x (H.coefficient (other a.terms).quad))
    (ha : Apart A₁ A₂) (hb : Apart A₃ A₄)
    (h₁ : S.Isolates (Evaluation.support A₁)) (h₂ : S.Isolates (Evaluation.support A₂))
    (h₃ : S.Isolates (Evaluation.support A₃)) (h₄ : S.Isolates (Evaluation.support A₄)) :
    ∃ T T' : ℝ, 0 < T ∧ 0 < T' ∧ ∀ r : ℝ, 0 < r → r < T → r < T' →
    ∃ (A : Relative.Curvature (U)) (f t₁ : Relative.Field (U)) (φ : ℝ → ℝ)
      (g₁ : Fin S.size → Model d × ℂ → ℝ),
      S.Framed R hx he hY hZ m A ∧ (U).Separate f A t₁ ∧ Retains φ B₀ ∧
      (∀ i, ContDiff ℝ ∞ (g₁ i)) ∧
      (∀ y i, A.vertical y i = dd (restrict y (g₁ i))) ∧
      ∀ᶠ y in 𝓝 x, ∃ (K₁ : Plane.Cover (Fin S.size)) (v w : Plane.Field K₁),
        (∀ i j, K₁.weight i j = restrict y ((U).weight i j)) ∧
        (∀ i z, 0 ≤ K₁.weight i i z) ∧
        (Display.full f A t₁).potential y =
          (K₁.tests.energy (A.continuous y)).height w.asTest v.asTest ∧
        Shaped J₁ J₂ y r T (fun i => K₁.weight i i) (fun i => restrict y (g₁ i)) v.val ∧
        Shaped J₃ J₄ y r T' (fun i => K₁.weight i i) (fun i => restrict y (g₁ i)) w.val := by
  obtain ⟨A,hA⟩ := S.nearby_curvature R hx he hY hZ m
  obtain ⟨g₁,hg,hv,heq⟩ := Framed.vertical S R hx he hY hZ m hA
  obtain ⟨T,hT,ht⟩ := H.shaped_near (v := main a.terms) J₁ J₂ ha h₁ h₂
    (fun i => (hg i).continuous)
  obtain ⟨T',hT',ht'⟩ := H.shaped_near (v := other a.terms) J₃ J₄ hb h₃ h₄
    (fun i => (hg i).continuous)
  refine ⟨T,T',hT,hT',?_⟩
  intro r hr h h'
  obtain ⟨B₁,hB₁⟩ := ht r hr h
  obtain ⟨B₂,hB₂⟩ := ht' r hr h'
  obtain ⟨φ,_,_,_,hm,f,t₁,hsep,hf,ht⟩ := H.wide (max (max B₁ B₂) B₀) b M a A
    (Framed.reading S R hx he hY hZ m hA)
  have hφ : Retains φ (max (max B₁ B₂) B₀) := hm
  refine ⟨A,f,t₁,φ,g₁,hA,hsep,hφ.mono (le_max_right _ _),hg,hv,?_⟩
  filter_upwards [S.family_energy R hx he hY hZ f t₁ A,hB₁,hB₂,
    H.frame_clip (main a.terms) heq hf,H.frame_clip (other a.terms) heq ht]
    with y hy hy₁ hy₂ hf' ht'
  obtain ⟨K₁,v,w,hw,hn,hv',hw',he'⟩ := hy
  refine ⟨K₁,v,w,hw,hn,he',?_⟩
  rw [funext hv',funext hw',show (fun i => K₁.weight i i) = (fun i => restrict y (W₀ i))
    from funext fun i => hw i i]
  exact ⟨hy₁ φ (hφ.mono ((le_max_left B₁ B₂).trans (le_max_left _ _))) _ hf',
    hy₂ φ (hφ.mono ((le_max_right B₁ B₂).trans (le_max_left _ _))) _ ht'⟩

end FrameGauge
end System
end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
