import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDelignePassageBoundExcised
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointExciseWindow

/-! A single cutoff and a single excision for the smooth fibres near any window centre. -/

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

include hx in
theorem common_cutoff [CompactSpace Q.Orbits]
    (F : Projection (stableSystem hr) Q P)
    (hf : ∀ i y (hy : y ∈ (Q i).coordinates.domain),
      Q.orbit ⟨i, y, hy⟩ ∈ F.nodeLocus → ∀ᶠ w in 𝓝 y, F.FibreFlat m i w)
    {D : Symbol.Germ B (k₀ j) (P j).coordinates x}
    (hW : Evaluation.Realizes D W) (hw : x ∈ W.domain) :
    ∃ (E : Passage.Excision F m) (φ : ℝ → ℝ),
      ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ φ 0 = 0 ∧
      ∀ᶠ y in 𝓝 x, ∀ (hy : y ∈ (P j).coordinates.domain)
        (_ : Smooth (P.curve j y).prestable.projection) (hv : y ∈ W.domain),
        WeightedReading R hy he hY hZ m F E hv φ
          (smoothHeight R hy he hY hZ m F (hW.geometric y hv)) := by
  obtain ⟨E, U₁, c, _, hk, hb⟩ := Passage.bound_excised F R j he hY hZ m D hf hx hW hw
  obtain ⟨φ, hφ, hc, h₀, hr'⟩ := Relative.scalar_cutoff (c + 1 + 1)
  have h₁ : Retains φ (c + 1) := fun t ht => hr' t (ht.trans_lt (lt_add_one _))
  refine ⟨E, φ, hφ, hc, h₀, ?_⟩
  filter_upwards [hb] with y h hy hs hv
  have hg := hW.geometric y hv
  have h₂ := orbit_window_bound R hy he hY hZ m F E hv hg U₁ hk h.2.1 h.2.2
  exact fixed_reading R hy he hY hZ m F E hv hg h₂
    (wide_excised R hy he hY hZ m hv hg F E (h.1 hv)) hφ hc h₀ h₁

theorem common_norm [CompactSpace Q.Orbits]
    {V₀ : NormalWindows k₀} (h : AdaptedWindows V₀)
    (F : Projection (stableSystem hr) Q P)
    (hf : ∀ i y (hy : y ∈ (Q i).coordinates.domain),
      Q.orbit ⟨i, y, hy⟩ ∈ F.nodeLocus → ∀ᶠ w in 𝓝 y, F.FibreFlat m i w) :
    ∃ (E : Passage.Excision F m) (φ : ℝ → ℝ),
      ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ φ 0 = 0 ∧
      ∀ᶠ y in 𝓝 x, ∀ (hy : y ∈ (P j).coordinates.domain)
        (_ : Smooth (P.curve j y).prestable.projection),
        ∃ (hw : y ∈ (V₀.patch j x hx).domain) (b : ℝ),
          WeightedReading R hy he hY hZ m F E hw φ b ∧
          smoothNorm R hy he hY hZ m F h.geometric =
            Real.exp b / Complex.normSq ((V₀.patch j x hx).coeff y) := by
  obtain ⟨B, hB, D, hD, _⟩ := h j x hx
  obtain ⟨E, φ, hφ, hc, h₀, hb⟩ :=
    common_cutoff R hx he hY hZ m F hf hD (V₀.contains j x hx)
  refine ⟨E, φ, hφ, hc, h₀, ?_⟩
  filter_upwards [hb, (V₀.patch j x hx).isOpen.eventually_mem (V₀.contains j x hx)]
    with y hy hw hd hs
  exact ⟨hw, _, hy hd hs hw, smoothNorm_eq R hd he hY hZ m F h.geometric (hD.geometric y hw)⟩

end System
end Fibre
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
