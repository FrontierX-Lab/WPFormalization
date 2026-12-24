import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneRetainedGerm

/-! Two local bounds on the transition region and one elsewhere suffice for weighted comparison. -/

noncomputable section
set_option autoImplicit false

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

open Moving Moving.FibreIntegral Moving.FibreIntegral.Relative
open Relative.Density

local notation "U" => familyCover S R hx he hY hZ
local notation "L" i => Patch.sheet (S.patch i) R hx he hY hZ
local notation "H" i => Patch.familyPoint (S.patch i) R hx he hY hZ

open Plane

local notation "I" i => Patch.i (S.patch i)
local notation "K" i => closedBall (0 : ℂ) (Disk.r (S.disk i))


def Under (i : Fin S.size) (q : Model e → ℝ) (z : ℂ) (b : ℝ) : Prop :=
  InFrame m (I i) q ((L i) (x, z)) ∧ ‖q ((L i) (x, z))‖ < b

def Guarded (E : Passage.Excision F m) (v q : Fin S.size → Model e → ℝ) (b : ℝ) : Prop :=
  ∀ i z, z ∈ (K i) → (S.patch i).a z ∈ tsupport (E.weight (I i)) →
    let h₁ := S.Under R hx he hY hZ m i (v i) z b
    let h₂ := S.Under R hx he hY hZ m i (q i) z b
    (h₁ ∨ h₂) ∧ ((S.patch i).a z ∈ E.K (I i) → h₁ ∧ h₂)

def TracksCut (v : Fin S.size → Model e → ℝ) (g : Relative.Field (U)) (φ : ℝ → ℝ) : Prop :=
  ∀ i z, z ∈ (K i) → g.val i =ᶠ[𝓝 (x, z)] (φ ∘ v i) ∘ (L i)

theorem guarded_compare (E : Passage.Excision F m)
    {A : Relative.Curvature (U)} (ha : S.Framed R hx he hY hZ m A)
    {w g g' f f' : Relative.Field (U)}
    (hw : ∀ i z, z ∈ (K i) → w.val i =ᶠ[𝓝 (x, z)] E.weight (I i) ∘ (L i))
    {v q : Fin S.size → Model e → ℝ} {φ η : ℝ → ℝ} {b : ℝ}
    (hb : S.Guarded R hx he hY hZ m E v q b) (hφ : Retains φ b) (hη : Retains η b)
    (hg : S.TracksCut R hx he hY hZ v g φ) (hg' : S.TracksCut R hx he hY hZ v g' η)
    (hf : S.TracksCut R hx he hY hZ q f φ) (hf' : S.TracksCut R hx he hY hZ q f' η) :
    S.weighted R hx he hY hZ w g' A f' = S.weighted R hx he hY hZ w g A f := by
  apply S.weighted_pair R hx he hY hZ
  intro i z hz
  have hk : z ∈ (K i) := ball_subset_closedBall
    (ball_subset_ball (S.disk i).small_lt.le
      ((S.motion R hx he hY hZ).inner i (subset_tsupport _ hz)))
  have hp : Tendsto (fun r => (x,r)) (𝓝 z) (𝓝 (x,z)) := tendsto_const_nhds.prodMk_nhds tendsto_id
  have ht := ((S.patch i).sheet_near R hx he hY hZ hk).1.continuousAt.tendsto.comp hp
  rw [(S.patch i).sheet_at R hx he hY hZ hk] at ht
  have heq := (hw i z hk).comp_tendsto hp
  by_cases h : (S.patch i).a z ∈ tsupport (E.weight (I i))
  · obtain ⟨hs,hs'⟩ := hb i z hk h
    have hu := fun hu : S.Under R hx he hY hZ m i (v i) z b =>
      S.retained_germ R hx he hY hZ m ha f hk hη hφ hu.1 hu.2 (hg' i z hk) (hg i z hk)
    have hv := fun hv : S.Under R hx he hY hZ m i (q i) z b =>
      S.retained_germ R hx he hY hZ m ha g hk hφ hη hv.1 hv.2 (hf i z hk) (hf' i z hk)
    by_cases hc : (S.patch i).a z ∈ E.K (I i)
    · obtain ⟨h₁,h₂⟩ := hs' hc
      exact Or.inr (Or.inl ⟨(hu h₁).1.symm,(hv h₂).1.self_of_nhds⟩)
    refine Or.inr (Or.inr ⟨heq.trans ?_,?_⟩)
    · filter_upwards [ht.eventually ((E.closed _).isOpen_compl.eventually_mem hc)] with r hr
      exact E.outside _ _ hr
    rcases hs with h₁|h₂
    · exact Or.inl ⟨(hu h₁).1.self_of_nhds.symm,(hu h₁).2⟩
    exact Or.inr ⟨(hv h₂).1.self_of_nhds,(hv h₂).2⟩
  exact Or.inl (heq.trans ((notMem_tsupport_iff_eventuallyEq.mp h).comp_tendsto ht))

end System
end Fibre
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
