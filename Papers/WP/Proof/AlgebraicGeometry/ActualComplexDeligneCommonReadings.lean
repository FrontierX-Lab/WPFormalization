import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneJointReadings
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneCanonicalComparison
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneSpecializedPair

/-! Use one cutoff for the two original centres and their two joint presentations. -/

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

variable {j' : Index Y} {x' : Model d} (hx' : x' ∈ (P j').coordinates.domain)
    [Smooth (P.curve j' x').prestable.projection]
local notation "C₁" => Pieces.curve P j' x'
variable {X₁ : Triple (P.curve j' x')} {X₂ : Triple (P.curve j x)}
    {P₁ : Resolved X₁ a b c} {P₂ : Resolved X₂ a b w} {t u : ℝ}

theorem common_readings (α : (C₁) ⟶ (C₀))
    (h₁ : Evaluation.GeometricSolution (C₁) P₁) (h₂ : Evaluation.GeometricSolution (C₀) P₂)
    (b₀ : TripleFrame base) (F : Projection (stableSystem hr) Q P)
    (ht : WideReadings R hx' he hY hZ m F P₁ (Iso.refl _) t)
    (hu : WideReadings R hx he hY hZ m F P₂ (Iso.refl _) u) :
    ∃ (φ : ℝ → ℝ) (v w : ℝ),
      CentreReading R hx' he hY hZ m F P₁ (Iso.refl _) φ t ∧
      CentreReading R hx he hY hZ m F P₂ (Iso.refl _) φ u ∧
      CentreReading R hx he hY hZ m F P₁ (asFamilyIso α) φ v ∧
      CentreReading R hx he hY hZ m F P₂ (Iso.refl _) φ w ∧
      Overlap P₁.norm.data P₂.norm.data (asFamilyIso α) v w := by
  obtain ⟨r,hr⟩ := joint_readings R hx he hY hZ m (asFamilyIso α) h₁ h₂ b₀ F
  obtain ⟨s,hs⟩ := ht
  obtain ⟨d,hd⟩ := hu
  let b := max r (max s d)
  obtain ⟨φ,hφ,hc,hz,hb⟩ := Relative.scalar_cutoff (b + 1)
  have hp : Retains φ b := fun y hy => hb y (lt_of_le_of_lt hy (lt_add_one b))
  obtain ⟨v,w,hv,hw,ho⟩ := hr φ hφ hc hz (hp.mono (le_max_left _ _))
  have hq := hp.mono (le_max_right r (max s d))
  exact ⟨φ,v,w,hs φ hφ hc hz (hq.mono (le_max_left _ _)),
    hd φ hφ hc hz (hq.mono (le_max_right _ _)),hv,hw,ho⟩

end System
end Fibre
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
