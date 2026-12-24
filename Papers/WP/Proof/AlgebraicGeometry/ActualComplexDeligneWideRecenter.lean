import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneExcisedNorm

/-! Retain the geometric coefficients and the gauges for arbitrarily wide scalar cutoffs. -/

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
open Deligne Deligne.Symbol Moving Moving.FibreIntegral Moving.FibreIntegral.Relative
open Relative.Density Plane FrameGauge

local notation "C₀" => Pieces.curve P j x
local notation "U" T => familyCover T R hx he hY hZ

variable {k₀ : DetFrames P} {x₀ : Model d}
    {M : Symbol.Germ B (k₀ j) (P j).coordinates x₀}
    {W : NormalWindow k₀ j}


def ReadsAt (T : System F (C₀)) (hw : x ∈ W.domain) (g f : Relative.Field (U T))
    (η : ℝ → ℝ) : Prop :=
  ∃ (hT : T.Isolates (Set.range (C₀).prestable.marks))
    (B : Type) (_ : CommRing B) (p : pt B ⟶ (P.family j).base) (_ : IsOpenImmersion p)
    (s : Model d → Point (pt B))
    (hs : ∀ᶠ y in 𝓝 x, s y ≫ p = (P j).coordinates.point y)
    (_ : Smooth (cartesianStableFamily base p).prestable.projection)
    (v q : PowerPair (cartesianStableFamily base p)),
    let H := T.isolatedGauge R hx p s hs he hY hZ m hT
    FourEquations (P := P) (j := j) (s := s) hs.self_of_nhds v q (Iso.refl _) (W.solution x hw) ∧
    H.Follows v g η ∧ H.Follows q f η

set_option maxHeartbeats 1200000 in
-- Reuse the four specialized equations on a different system of disks over the same point.
theorem wide_recenter (hw : x ∈ W.domain) (hg : Evaluation.GeometricSolution (C₀) (W.solution x hw))
    (F : Projection (stableSystem hr) Q P)
    (T : System F (C₀)) (ht : T.Isolates (windowSites hw)) :
    ∃ b : ℝ, ∀ η : ℝ → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η → η 0 = 0 → Retains η b →
    ∃ (A : Relative.Curvature (U T)) (g f : Relative.Field (U T)),
      T.Framed R hx he hY hZ m A ∧ (U T).Separate g A f ∧
      ReadsAt R hx he hY hZ m T hw g f η ∧
      (∀ r, (T.disk r).point 0 ∉ windowSites hw →
        ∀ z ∈ tsupport (T.weight r r), F.FibreFlat m (T.patch r).i ((T.patch r).a z) →
          ((Display.full g A f).slice x).value r z = 0) ∧
      smoothHeight R hx he hY hZ m F hg = (Display.full g A f).potential x := by
  obtain ⟨b,hb⟩ := smoothHeight_spec R hx he hY hZ m F hg
  obtain ⟨φ,hφ,hc,hz,hb'⟩ := Relative.scalar_cutoff (b + 1)
  obtain ⟨_,_,_,_,B,hB,p,hp,s,hs,hq,v,q,_,_,hv,_,_,_⟩ :=
    hb φ hφ hc hz (fun r hr => hb' r (hr.trans_lt (lt_add_one _)))
  have hT := Isolates.marked T hw ht
  let J := T.isolatedGauge R hx p s hs he hY hZ m hT
  obtain ⟨A,hA⟩ := T.nearby_curvature R hx he hY hZ m
  let P₀ := W.solution x hw
  let X := (k₀ j).read ((P j).coordinates.point x)
  have hv' := hv
  simp only [FourEquations,forward_id,RingHom.id_apply] at hv'
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hv'
  obtain ⟨C,hC,hc₁,hc₂,_,hd⟩ := hg.pair
  obtain ⟨b₁,h₁'⟩ := J.prescribed_lifts v q P₀.norm.data C
    ⟨h₁,h₂⟩ ⟨h₃.trans hc₁.symm,h₄.trans hc₂.symm⟩ (Evaluation.SimplePair.realized hg) hC hd hA
  obtain ⟨g₁,g₂,_,_⟩ := hg
  have hu := J.all_roots v.cubic P₀.norm.data.cubic h₁ (by decide) X P₀.norm.allowed.cubic g₁
    (fun i r hr h => ht i r hr (Or.inl (Or.inl (Or.inl (Or.inl h)))))
  have hw' := J.all_roots v.quad P₀.norm.data.quad h₂ (by decide) X P₀.norm.allowed.quad g₂
    (fun i r hr h => ht i r hr (Or.inl (Or.inl (Or.inl (Or.inr h)))))
  obtain ⟨b₂,h₂'⟩ := J.flat_outside v hA hu hw'
  refine ⟨max b (max b₁ b₂),?_⟩
  intro η hη hk h₀ he₀
  have he' := he₀.mono (le_max_right _ _)
  obtain ⟨g,f,hsep,hg',hf⟩ := h₁' η hη hk h₀ (he'.mono (le_max_left _ _))
  refine ⟨A,g,f,hA,hsep,⟨hT,B,hB,p,hp,s,hs,hq,v,q,hv,hg',hf⟩,?_,?_⟩
  · intro r hn z hzr
    apply h₂' g f η hg' (he'.mono (le_max_right _ _)) r
    · exact fun h => hn (Or.inl (Or.inl (Or.inl h)))
    · have hww : restrict x ((U T).weight r r) = T.weight r r :=
        funext (T.family_weight R hx he hY hZ r r)
      rwa [hww]
  apply centres_self R hx he hY hZ m (hb η hη hk h₀ (he₀.mono (le_max_left _ _)))
  exact ⟨T,A,hA,hT,B,hB,p,hp,s,hs,hq,v,q,g,f,hv,hg',hf,rfl⟩

end System
end Fibre
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
