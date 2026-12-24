import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetDiskLogEquations
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneWidePair

/-! Two quotient equations can be cut off simultaneously at an arbitrarily large bound. -/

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

open Moving.FibreIntegral

variable {a : Index Y} {x : Model d} (S : System F (P.curve a x))
    (R : P.Pairs) (hx : x ∈ (P a).coordinates.domain)
    (he : e = d + 1) (hY : chartAtlas Y) (hZ : chartAtlas Z)
    [Smooth (P.curve a x).prestable.projection]
    [∀ i, SmoothOfRelativeDimension d (Y i).ground]

include R hx he hY hZ

open Moving Moving.FibreIntegral Moving.FibreIntegral.Relative

local notation "U" => familyCover S R hx he hY hZ
local notation "L" i => Patch.sheet (S.patch i) R hx he hY hZ

local notation "I" i => Patch.i (S.patch i)
local notation "K" i => closedBall (0 : ℂ) (Disk.r (S.disk i))

variable [∀ i, LocallyOfFiniteType (Z i).ground]
    {l : Fin (n + 1)} {B : Q.Pairs} (m : Hermitian.Metric (line B l))



theorem wide_equations (B₀ : ℝ) {a b c d' : Fin S.size → Model e → ℂ}
    (h : S.LogEquations R hx he hY hZ m a b)
    (h' : S.LogEquations R hx he hY hZ m c d')
    (hp : ∀ i z, z ∈ (K i) →
      (a i ((L i) (x, z)) ≠ 0 ∧ b i ((L i) (x, z)) ≠ 0) ∨
      (c i ((L i) (x, z)) ≠ 0 ∧ d' i ((L i) (x, z)) ≠ 0))
    (A : Relative.Curvature (U))
    (hA : ∀ i z, z ∈ (K i) → ∀ u v, coefficients (A.form i) u v (x, z) =
      readMetric m (I i) (L i) (x, z) u v) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ φ 0 = 0 ∧
      (∀ q : ℝ, ‖q‖ ≤ B₀ → φ =ᶠ[𝓝 q] id) ∧ ∃ s t : Relative.Field (U), (U).Separate s A t ∧
        (∀ i z, z ∈ (K i) → s.val i =ᶠ[𝓝 (x, z)]
          (φ ∘ (quotientLog m (I i) (a i) (b i))) ∘ (L i)) ∧
        (∀ i z, z ∈ (K i) → t.val i =ᶠ[𝓝 (x, z)]
          (φ ∘ (quotientLog m (I i) (c i) (d' i))) ∘ (L i)) := by
  refine S.wide_pair R hx he hY hZ m B₀ _ _ (S.equations_compatible R hx he hY hZ m h)
    (S.equations_compatible R hx he hY hZ m h') ?_ A hA
  intro i z hz
  have hy := (((S.patch i).sheet_near R hx he hY hZ hz).2.self_of_nhds).1
  rcases hp i z hz with ⟨ha, hb⟩|⟨hc, hd⟩
  · obtain ⟨h₁, h₂, _⟩ := h.1 i z hz
    exact Or.inl (quotientLog_regular m hy h₁ h₂ ha hb)
  obtain ⟨h₁, h₂, _⟩ := h'.1 i z hz
  exact Or.inr (quotientLog_regular m hy h₁ h₂ hc hd)

end System

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
