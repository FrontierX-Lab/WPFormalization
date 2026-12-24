import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneFixedWeight

/-! Pass from arbitrarily wide cutoffs to one fixed scalar cutoff on the regular region. -/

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


open MeasureTheory

def WindowBound (F : Projection (stableSystem hr) Q P) (E : Passage.Excision F m)
    (hw : x ∈ W.domain) (b : ℝ) : Prop :=
  ∀ (T : System F (C₀)), T.Isolates (windowSites hw) →
    ∀ (hT : T.Isolates (Set.range (C₀).prestable.marks))
      (B : Type) (_ : CommRing B) (p : pt B ⟶ (P.family j).base) (_ : IsOpenImmersion p)
      (s : Model d → Point (pt B))
      (hs : ∀ᶠ y in 𝓝 x, s y ≫ p = (P j).coordinates.point y)
      (_ : Smooth (cartesianStableFamily base p).prestable.projection)
      (v q : PowerPair (cartesianStableFamily base p)),
      let H := T.isolatedGauge R hx p s hs he hY hZ m hT
      FourEquations (P := P) (j := j) (s := s) hs.self_of_nhds v q (Iso.refl _) (W.solution x hw) →
        T.Guarded R hx he hY hZ m E (H.value v) (H.value q) b

theorem fixed_reading (F : Projection (stableSystem hr) Q P) (E : Passage.Excision F m)
    (hw : x ∈ W.domain) (hg : Evaluation.GeometricSolution (C₀) (W.solution x hw))
    {b t : ℝ} (hb : WindowBound R hx he hY hZ m F E hw b)
    (ht : WideExcised R hx he hY hZ m F E hw t)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) (h₀ : φ 0 = 0)
    (hc : Retains φ b) :
    WeightedReading R hx he hY hZ m F E hw φ t := by
  obtain ⟨T,hT,c,hh⟩ := ht
  obtain ⟨η,hη,hk',h₀',hr'⟩ := Relative.scalar_cutoff (max b c + 1)
  have he' : Retains η (max b c) := fun u hu => hr' u (hu.trans_lt (lt_add_one _))
  obtain ⟨A,g,f,hA,_,hr,heq⟩ := hh η hη hk' h₀' (he'.mono (le_max_right _ _))
  obtain ⟨hM,B,hB,p,hp,s,hs,hq,v,q,hv,hg',hf'⟩ := hr
  let J := T.isolatedGauge R hx p s hs he hY hZ m hM
  have hu := hb T hT hM B hB p hp s hs hq v q hv
  have hv' := hv
  simp only [FourEquations,forward_id,RingHom.id_apply] at hv'
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hv'
  obtain ⟨C,hC,hc₁,hc₂,_,_⟩ := hg.pair
  obtain ⟨g₁,hg₁⟩ := J.fixed_lift v (W.solution x hw).norm.data
    ⟨h₁,h₂⟩ (Evaluation.SimplePair.realized hg) hφ hk h₀
  obtain ⟨f₁,hf₁⟩ := J.fixed_lift q C ⟨h₃.trans hc₁.symm,h₄.trans hc₂.symm⟩ hC hφ hk h₀
  obtain ⟨w,hw'⟩ := T.excision_field R hx he hY hZ E
  refine ⟨T,A,g₁,f₁,hT,hA,⟨hM,B,hB,p,hp,s,hs,hq,v,q,hv,hg₁,hf₁⟩,?_⟩
  rw [heq,← weighted_at R hx he hY hZ m T E w hw' g f A,
    ← weighted_at R hx he hY hZ m T E w hw' g₁ f₁ A]
  exact T.guarded_compare R hx he hY hZ m E hA hw' hu hc (he'.mono (le_max_left _ _))
    hg₁ hg' hf₁ hf'

end System
end Fibre
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
