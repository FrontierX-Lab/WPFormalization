import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneRecenter

/-! Evaluate on any smooth member, including smooth members of singular families. -/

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

theorem cut_norm {V₀ : NormalWindows k₀} (h : Evaluation.GeometricWindows V₀)
    (hw : x ∈ W.domain) (hg : Evaluation.GeometricSolution (C₀) (W.solution x hw))
    (F : Projection (stableSystem hr) Q P)
    (T : System F (C₀)) (ht : T.Isolates (windowSites hw)) :
    ∃ (A : Relative.Curvature (U T)) (g f : Relative.Field (U T)),
      T.Framed R hx he hY hZ m A ∧ (U T).Separate g A f ∧
      ∀ ρ : Fin T.size → ℂ → ℝ,
        (∀ i z, T.weight i i z ≠ 0 → ρ i z ≠ 1 →
          (T.disk i).point 0 ∉ windowSites hw ∧
          F.FibreFlat m (T.patch i).i ((T.patch i).a z)) →
        smoothNorm R hx he hY hZ m F h =
          Real.exp (∑ i, ∫ z, (ρ i z * T.weight i i z) *
            ((Display.full g A f).slice x).value i z) / Complex.normSq (W.coeff x) := by
  obtain ⟨A,g,f,hA,hsep,hz,heq⟩ := recenter R hx he hY hZ m hw hg F T ht
  refine ⟨A,g,f,hA,hsep,?_⟩
  intro ρ hρ
  rw [smoothNorm_eq R hx he hY hZ m F h hg,heq,Display.read]
  congr 2
  unfold Slice.height Density.Partition.integral
  apply Finset.sum_congr rfl
  intro i _
  apply integral_congr_ae
  filter_upwards with z
  have hw : ((Display.full g A f).slice x).cover.wt i z = T.weight i i z :=
    T.family_weight R hx he hY hZ i i z
  rw [hw]
  by_cases h₀ : T.weight i i z = 0
  · rw [h₀,mul_zero]
  by_cases h₁ : ρ i z = 1
  · rw [h₁,one_mul]
  obtain ⟨ha,hb⟩ := hρ i z h₀ h₁
  rw [hz i ha z (subset_tsupport _ h₀) hb,mul_zero,mul_zero]

end System
end Fibre
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
