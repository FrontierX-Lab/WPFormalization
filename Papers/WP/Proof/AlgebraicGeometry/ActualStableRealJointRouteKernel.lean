import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointRouteRead

/-! Recovering vertical directions from the base comparison. -/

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

namespace Passage

variable (F : Projection (stableSystem hr) Q P) (R : P.Pairs)
    (i : Index Z) (j : Index Y) {x : Model d}

local notation "J" => F.onIndex i
local notation "A" => R J j

local notation "L" => MarkedChartSpan.right (ComparisonChart.span (Landing.chart (F i)))
local notation "M" => MarkedChartSpan.left (Pair.span A)
local notation "B" => pullback.fst L M
local notation "V" => pullback.snd L M

local notation "N" => MarkedChartSpan.right (Pair.span A)
local notation "G" => StableMarkedFamilyOver.family (P.family j)

local notation "o" => IsLocalRing.closedPoint ℂ

local notation "π" => PointedPrestableFamily.projection (StableMarkedCurveFamily.prestable G)

open Jet (base red)

theorem route_kernel {y : Model e} (hy : y ∈ (Q i).coordinates.domain)
    {γ : Model e → Point (pullback L M)}
    (hγ : letI := (A).affine
          letI := (P J).affine
          AnalyticPoints γ y)
    (hp : ∀ᶠ z in 𝓝 y, γ z ≫ B = (F i).point z)
    {b : Model e → Model d} (hb : AnalyticAt ℂ b y)
    (hc : ∀ᶠ z in 𝓝 y, b z ∈ (P j).coordinates.domain ∧
      γ z ≫ V ≫ N = (P j).coordinates.point (b z)) :
    letI := (A).affine
    letI := (P J).affine
    (∀ v, fderiv ℂ b y v = 0 ↔
      Jet.point hγ v ≫ V ≫ N = base ≫ γ y ≫ V ≫ N) ∧
    ∀ v, fderiv ℂ b y v = 0 → fderiv ℂ (F.onChart i) y v = 0 := by
  let _ := (A).affine
  let _ := (P J).affine
  let _ := (P j).affine
  let _ : Etale N := (A).right
  have hi : ∀ v, fderiv ℂ b y v = 0 ↔
      Jet.point hγ v ≫ V ≫ N = base ≫ γ y ≫ V ≫ N := by
    intro v
    constructor
    · intro hv
      have h := Jet.push hγ ((P j).coordinates.analytic _ hc.self_of_nhds.1) (V ≫ N)
        b hb.differentiableAt rfl (hc.mono fun _ h => h.2) v
      rwa [hv, Jet.point_zero, ← hc.self_of_nhds.2] at h
    intro h
    let q := (V ≫ N) ≫ (P j).coordinates.projection
    apply Jet.zero_direction hγ v q b _ hb.differentiableAt
    · rw [show q = (V ≫ N) ≫ _ from rfl, ← Category.assoc, h, Category.assoc,
        hc.self_of_nhds.2,(P j).coordinates.section_eq _ hc.self_of_nhds.1]
    filter_upwards [hc] with z hz
    rw [show q = (V ≫ N) ≫ _ from rfl, ← Category.assoc,hz.2,
      (P j).coordinates.section_eq _ hz.1]
  refine ⟨hi,?_⟩
  intro v hv
  have hm := Jet.constant N (a := Jet.point hγ v ≫ V)
    ((Category.assoc _ _ _).trans ((hi v).mp hv))
  have hv' : Jet.point hγ v ≫ V ≫ M = base ≫ γ y ≫ V ≫ M := by
    rw [← Category.assoc red, Jet.point_red] at hm
    simpa only [Category.assoc]
      using congrArg (· ≫ M) hm
  let q := (V ≫ M) ≫ (P J).coordinates.projection
  have hl : ∀ᶠ z in 𝓝 y, γ z ≫ q = param (F.onChart i z) := by
    filter_upwards [hp,(Q i).coordinates.isOpen.eventually_mem hy] with z hz h
    rw [show q = (V ≫ M) ≫ _ from rfl, ← pullback.condition, ← Category.assoc,
      ← Category.assoc, hz, (F i).right _ h]
    exact (P J).coordinates.section_eq _ (F.mapsChart i h)
  apply Jet.zero_direction hγ v q _ hl (F.analytic i _ hy).differentiableAt
  rw [← hl.self_of_nhds, show q = (V ≫ M) ≫ _ from rfl, ← Category.assoc,
    hv', Category.assoc, Category.assoc]

end Passage
end Fibre
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
