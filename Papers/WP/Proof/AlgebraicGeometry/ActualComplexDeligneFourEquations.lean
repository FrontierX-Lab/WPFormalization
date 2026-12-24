import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneCanonicalDisplay

/-! The four specialized equations of a moving symbol, on either side of a marked isomorphism. -/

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

local notation "base" => StableMarkedFamilyOver.family (P.family j)
local notation "G" => cartesianStableFamily base p
open Deligne Deligne.Symbol Moving Moving.FibreIntegral Moving.FibreIntegral.Relative
open Relative.Density Plane FrameGauge

local notation "C₀" => Pieces.curve P j x

variable {a b : ℕ} {c w : ℂ} {X₀ : Triple C} {X₁ : Triple (P.curve j x)}
    {P₀ : Resolved X₀ a b c} {Q₀ : Resolved X₁ a b w} {α : C ≅ (P.curve j x)}

variable {p s} {h : s x ≫ p = (P j).coordinates.point x}
    {v q : PowerPair (cartesianStableFamily (P.family j).family p)}

theorem auxiliary_sections {r l : ℕ} {D₁ : Cut C 3 r} {D₂ : Cut C 2 l}
    {A : Data X₀ a b} (h₁ : Good D₁) (h₂ : Good D₂)
    (e₁ : HEq A.cubic D₁) (e₂ : HEq A.quad D₂) :
    A.cubic.eqn = D₁.eqn ∧ A.quad.eqn = D₂.eqn := by
  obtain ⟨r,_,_⟩ := Normalized.columns X₀ h₁ h₂
  obtain ⟨rfl,rfl⟩ := Split.counts A r (Iso.refl _)
  obtain rfl := eq_of_heq e₁
  obtain rfl := eq_of_heq e₂
  exact ⟨rfl,rfl⟩

def FourEquations (h : s x ≫ p = (P j).coordinates.point x)
    (v q : PowerPair (cartesianStableFamily (P.family j).family p))
    (α : C ≅ (P.curve j x)) (P₀ : Resolved X₀ a b c) : Prop :=
  let u := specializeAt base p (s x) h
  u v.cubic.val = forward α P₀.norm.data.cubic.eqn ∧
    u v.quad.val = forward α P₀.norm.data.quad.eqn ∧
    u q.cubic.val = forward α P₀.H.eqn ∧ u q.quad.val = forward α P₀.I.eqn

theorem FourEquations.source (N : Normalized.Comparison P₀ Q₀ α)
    (hv : Presents (P := P) (j := j) (s := s) h v N.transported)
    (hq : Presents (P := P) (j := j) (s := s) h q N.first) :
    FourEquations (P := P) (j := j) (s := s) h v q α P₀ := by
  obtain ⟨r,t⟩ := auxiliary_sections (P₀.hH.move α) (P₀.hI.move α) N.firstD N.firstE
  simp only [FourEquations,← marked_map]
  exact ⟨hv.1,hv.2,hq.1.trans r,hq.2.trans t⟩

theorem FourEquations.target (N : Normalized.Comparison P₀ Q₀ α)
    (hv : Presents (P := P) (j := j) (s := s) h v Q₀.norm.data)
    (hq : Presents (P := P) (j := j) (s := s) h q N.second) :
    FourEquations (P := P) (j := j) (s := s) h v q (Iso.refl _) Q₀ := by
  obtain ⟨r,t⟩ := auxiliary_sections Q₀.hH Q₀.hI N.secondD N.secondE
  simp only [FourEquations,forward_id,RingHom.id_apply]
  exact ⟨hv.1,hv.2,hq.1.trans r,hq.2.trans t⟩

variable {k₀ : DetFrames P} {x₀ : Model d}
    {M : Symbol.Germ B (k₀ j) (P j).coordinates x₀}
    {W : NormalWindow k₀ j}

theorem FourEquations.window (hW : Evaluation.Realizes M W) (hw : x ∈ W.domain) :
    FourEquations (P := P) (j := j) (s := M.point) (hW.projects x hw)
      (main M.seed.terms) (other M.seed.terms)
      (Iso.refl _) (W.solution x hw) := by
  simp only [FourEquations,forward_id,RingHom.id_apply]
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hW.equations x hw
  exact ⟨h₁,h₂,h₃,h₄⟩

end System

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
