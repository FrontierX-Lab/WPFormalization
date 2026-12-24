import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneWindowReading
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneCanonicalComparison
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneSpecializedPair

/-! A central height measured in an arbitrary affine presentation of the chosen fibre. -/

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

theorem joint_readings {X₁ : Triple (C₀)}
    {P₀ : Resolved X₀ a b c} {Q₀ : Resolved X₁ a b w} (α : C ≅ (C₀))
    (h₁ : Evaluation.GeometricSolution C P₀) (h₂ : Evaluation.GeometricSolution (C₀) Q₀)
    (b₀ : TripleFrame base) (F : Projection (stableSystem hr) Q P) :
    ∃ b : ℝ, ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → φ 0 = 0 →
      Retains φ b → ∃ t u : ℝ, CentreReading R hx he hY hZ m F P₀ α φ t ∧
        CentreReading R hx he hY hZ m F Q₀ (Iso.refl _) φ u ∧
        Overlap P₀.norm.data Q₀.norm.data α t u := by
  obtain ⟨N,T,A,_,_,hA,hT,B,hB,p,hp,s,hs,hd,v,q,v',q',_,hv,hq,hv',hq',b₁,hb⟩ :=
    canonical_comparison R hx he hY hZ m α h₁ h₂ b₀ F
  refine ⟨b₁,?_⟩
  intro φ hφ hc hz hr
  obtain ⟨g,f,g',f',_,_,hg,hf,hg',hf',ho⟩ := hb φ hφ hc hz hr
  refine ⟨_,_,?_,?_,ho⟩
  · exact ⟨T,A,hA,hT,B,hB,p,hp,s,hs,hd,v,q,g,f,
      FourEquations.source N hv hq,hg,hf,rfl⟩
  exact ⟨T,A,hA,hT,B,hB,p,hp,s,hs,hd,v',q',g',f',
    FourEquations.target N hv' hq',hg',hf',rfl⟩

end System
end Fibre
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
