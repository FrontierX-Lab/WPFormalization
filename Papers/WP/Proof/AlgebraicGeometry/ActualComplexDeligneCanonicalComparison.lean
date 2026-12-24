import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneTargetComparison

/-! Keep the actual marked-frame gauge and smooth affine chart in the overlap witness. -/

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


open Deligne Deligne.Symbol Moving Moving.FibreIntegral Moving.FibreIntegral.Relative
open Relative.Density Plane FrameGauge

local notation "C₀" => Pieces.curve P j x
local notation "U" T => familyCover T R hx he hY hZ

variable {a b : ℕ} {c w : ℂ} {X₀ : Triple C}

set_option maxHeartbeats 1600000 in
-- The affine lift and the common frame are chosen before the field family.
theorem canonical_comparison {X₁ : Triple (C₀)}
    {P₀ : Resolved X₀ a b c} {Q₀ : Resolved X₁ a b w} (α : C ≅ (C₀))
    (h₁ : Evaluation.GeometricSolution C P₀) (h₂ : Evaluation.GeometricSolution (C₀) Q₀)
    (b₀ : TripleFrame base) (F : Projection (stableSystem hr) Q P) :
    ∃ (B₁ : Normalized.Comparison P₀ Q₀ α) (T : System F (C₀))
      (A : Relative.Curvature (U T)),
      Evaluation.Aligned B₁ ∧ T.Isolates (Evaluation.sites B₁) ∧
      T.Framed R hx he hY hZ m A ∧
    ∃ hS : T.Isolates (Set.range (C₀).prestable.marks),
    ∃ (B : Type) (_ : CommRing B) (p : pt B ⟶ (P.family j).base) (_ : IsOpenImmersion p)
      (s : Model d → Point (pt B))
      (hs : ∀ᶠ y in 𝓝 x, s y ≫ p = (P j).coordinates.point y)
      (_ : Smooth (cartesianStableFamily base p).prestable.projection)
      (v q v' q' : PowerPair (cartesianStableFamily base p)),
      let H := T.isolatedGauge R hx p s hs he hY hZ m hS
      AnalyticPoints s x ∧
      Presents hs.self_of_nhds v B₁.transported ∧ Presents hs.self_of_nhds q B₁.first ∧
      Presents hs.self_of_nhds v' Q₀.norm.data ∧ Presents hs.self_of_nhds q' B₁.second ∧
      ∃ B₂ : ℝ, ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → φ 0 = 0 →
      Retains φ B₂ → ∃ g f g' f' : Relative.Field (U T),
      (U T).Separate g A f ∧ (U T).Separate g' A f' ∧
      H.Follows v g φ ∧ H.Follows q f φ ∧ H.Follows v' g' φ ∧ H.Follows q' f' φ ∧
      Overlap P₀.norm.data Q₀.norm.data α
        ((Display.full g A f).potential x) ((Display.full g' A f').potential x) := by
  obtain ⟨B₁,hB⟩ := Evaluation.aligned α hr h₁ h₂
  obtain ⟨T,ht⟩ := exists_isolating hr F (C₀) he hY hZ
    (hB.finite.union (Set.finite_range (C₀).prestable.marks))
  have hi : T.Isolates (Evaluation.sites B₁) := fun i z hz hu => ht i z hz (Or.inl hu)
  have hj : T.Isolates (Set.range (C₀).prestable.marks) :=
    fun i z hz hu => ht i z hz (Or.inr hu)
  obtain ⟨A,hA⟩ := T.nearby_curvature R hx he hY hZ m
  obtain ⟨B,hB',p,hp,s,hp',ha,hs⟩ := smooth_affine_base hx
  let H := T.isolatedGauge R hx p s hs he hY hZ m hj
  obtain ⟨v,q,v',q',hv,hq,hv',hq',hE⟩ := H.comparison_fields B₁ hB hi b₀ hA
  exact ⟨B₁,T,A,hB,hi,hA,hj,B,hB',p,hp,s,hs,hp',v,q,v',q',ha,hv,hq,hv',hq',hE⟩

end System

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
