import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneFamilyTermCoverDisk

/-! Smooth extension of the weighted integral across the nodal fibres of a window. -/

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
theorem weighted_germ [CompactSpace Q.Orbits]
    (F : Projection (stableSystem hr) Q P) (E : Passage.Excision F m)
    {D : Symbol.Germ B (k₀ j) (P j).coordinates x}
    (hD : Evaluation.Realizes D W) (hw : x ∈ W.domain)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) (h₀ : φ 0 = 0) :
    ∃ u : Model d → ℝ, ContDiff ℝ ∞ u ∧
      ∀ᶠ y in 𝓝 x, ∀ (hy : y ∈ (P j).coordinates.domain)
        (_ : Smooth (P.curve j y).prestable.projection) (hv : y ∈ W.domain) (b : ℝ),
        WeightedReading R hy he hY hZ m F E hv φ b → b = u y := by
  classical
  obtain ⟨α, hα, L, hL, hc⟩ :=
    FamilyTerm.exists_cover R hx he hY hZ m F E hD hw hφ hk h₀
  obtain ⟨f, hf, hs⟩ := FamilyBump.partition (fun i => (L i).bump) Finset.univ
  let Z₁ := FamilyTerm.weighted L f hf
  refine ⟨Z₁.height, Z₁.smooth, ?_⟩
  filter_upwards [hc, eventually_all.mpr hL] with y hc' hh hy hsm hv b hb
  obtain ⟨T, A, g, t, _, ha, hr₁, rfl⟩ := hb
  choose h h' using hh
  let C := (Display.full g A t).slice y
  let ρ := fun l z => E.weight (T.patch l).i ((T.patch l).a z)
  have hw' (l z) : C.cover.wt l z = T.weight l l z := T.family_weight R hy he hY hZ l l z
  have heq := FamilyTerm.integral (T.regular_centre R hy he hY hZ) C ρ L f hf h
    (T.complete_centre R hy he hY hZ) (fun i => h' i hy hsm hv T A g t ha hr₁)
    (fun l z hz hρ => hs _ (FamilyTerm.cover_disk R hy he hY hZ m F E L hc' T l z
      (fun he' => hz ((hw' l z).trans he')) hρ))
    (FamilyTerm.weight_continuous m F E T)
  symm
  refine heq.trans ?_
  apply Finset.sum_congr rfl
  intro l _
  apply integral_congr_ae
  filter_upwards with z
  rw [hw']

end System
end Fibre
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
