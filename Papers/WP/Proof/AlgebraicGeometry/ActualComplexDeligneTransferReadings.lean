import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneSameAdjustment
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneCanonicalComparison
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneSpecializedPair

/-! The same normalized target determines the unadjusted scalar on a second symbol. -/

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


variable {a b : ℕ} {c w : ℂ} {X₀ : Triple C}


variable {P₁ : Resolved ((k₀ j).read ((P j).coordinates.point x)) a b c}
    {P₂ : Resolved ((k₀ j).read ((P j).coordinates.point x)) a b w}
    {u : ℝ}

theorem transfer_readings (F : Projection (stableSystem hr) Q P)
    (h₁ : Evaluation.GeometricSolution (C₀) P₁) (h₂ : Evaluation.GeometricSolution (C₀) P₂)
    (hu : WideReadings R hx he hY hZ m F P₂ (Iso.refl _) u)
    (unique : ∀ φ t t', CentreReading R hx he hY hZ m F P₂ (Iso.refl _) φ t →
      CentreReading R hx he hY hZ m F P₂ (Iso.refl _) φ t' → t = t') :
    ∃ t : ℝ, WideReadings R hx he hY hZ m F P₁ (Iso.refl _) t := by
  obtain ⟨r,hr⟩ := joint_readings R hx he hY hZ m (Iso.refl _) h₁ h₂ (k₀ j) F
  obtain ⟨s,hs⟩ := hu
  have he (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
      (hz : φ 0 = 0) (hb : Retains φ (max r s)) :
      ∃ t : ℝ, CentreReading R hx he hY hZ m F P₁ (Iso.refl _) φ t ∧
        Related («k» := k₀) (i := j) (j := j) (x := x) (y := x)
          P₁.norm.data P₂.norm.data (𝟙 _) t u := by
    obtain ⟨v,y,hv,hy,ho⟩ := hr φ hφ hc hz (hb.mono (le_max_left _ _))
    have h := unique φ y u hy (hs φ hφ hc hz (hb.mono (le_max_right _ _)))
    subst y
    refine ⟨v,hv,?_⟩
    intro q hq
    obtain rfl := eq_of_heq hq
    have hi : asFamilyIso (𝟙 (C₀)) = Iso.refl _ := Iso.ext rfl
    rw [hi]
    exact ho
  obtain ⟨η,hη,hk,hz,hm⟩ := Relative.scalar_cutoff (max r s + 1)
  obtain ⟨t,_,ht⟩ := he η hη hk hz (fun z h => hm z (h.trans_lt (lt_add_one _)))
  refine ⟨t,max r s,?_⟩
  intro φ hφ hc hz' hb
  obtain ⟨v,hv,heq⟩ := he φ hφ hc hz' hb
  exact (same_adjustment ht heq).symm ▸ hv

end System
end Fibre
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
