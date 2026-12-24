import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetMarkDivision
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetMarkNumerator
/-! Extend a quotient of the contraction coefficient by the marking equation. -/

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


namespace Patch

variable {j : Index Y} {x : Model d}
    (D : Patch F (P.curve j x)) (R : P.Pairs) (hx : x ∈ (P j).coordinates.domain)

local notation "J" => F.onIndex D.i
local notation "A" => R J j

local notation:max "pt " B:max => Spec (CommRingCat.of B)
variable {B : Type} [CommRing B] (p : pt B ⟶ (P.family j).base)
    (s : Model d → Point (pt B))
    (hs : ∀ᶠ y in 𝓝 x, s y ≫ p = (P j).coordinates.point y)
local notation "pr" => PointedPrestableFamily.projection
  (StableMarkedCurveFamily.prestable (StableMarkedFamilyOver.family (P.family j)))
local notation "t" => lifted D R hx p s hs

local notation "C₀" => Pieces.curve P j x
local notation "G" => cartesianStableFamily (StableMarkedFamilyOver.family (P.family j)) p
local notation "u" => fibreMap p s hs
open Deligne.MarkTest
variable [IsOpenImmersion p]

variable (U : (pullback (P.family j).family.prestable.projection p).affineOpens)
    (c : Γ(pullback (P.family j).family.prestable.projection p, U.val))
    (hc : (actualStableMarkingDivisorIdeal
      (cartesianStableFamily (P.family j).family p)).ideal U = Ideal.span {c})

local notation "f₀" => Patch.markValue D R hx p s hs U c

variable [Smooth (P.curve j x).prestable.projection]

include hc in
theorem mark_unit (he : e = d + 1) (hY : chartAtlas Y) (hZ : chartAtlas Z)
    {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) D.disk.r)
    (hu : ⊤ ≤ (t) (D.a z) ⁻¹ᵁ U.val)
    (hi : ∀ i, D.disk.point z = (C₀).prestable.marks i → z = 0)
    {f : Model e → ℂ} (hf : D.Numerator (D.a z) f)
    (hh : ∀ᶠ v in 𝓝 (D.a z), f v = 0 ↔
      ∃ i, (t) v = ((t) v ≫ (G).prestable.projection) ≫ (G).prestable.marks i) :
    ∃ b : Model e → ℂ, AnalyticAt ℂ b (D.a z) ∧ b (D.a z) ≠ 0 ∧
      (∀ᶠ v in 𝓝 (D.a z), f v = (f₀) v * b v) ∧
      ∀ᶠ v in 𝓝 (D.a z), ∃ᶠ y in 𝓝 v, (f₀) y ≠ 0 := by
  have hg : AnalyticAt ℂ (f₀) (D.a z) := D.reading_analytic R hx p s hs c hz hu
  have ha : AnalyticAt ℂ f (D.a z) := D.numerator_analytic hf
  have hgf : ∀ᶠ v in 𝓝 (D.a z), (f₀) v = 0 ↔ f v = 0 := by
    filter_upwards [D.mark_near R hx p s hs U c hc hz hu, hh] with v hv hv'
    exact hv.trans hv'.symm
  have hn : (f₀) (D.a z) = 0 →
      fderiv ℂ (f₀) (D.a z) ≠ 0 ∧ fderiv ℂ f (D.a z) ≠ 0 := by
    intro h
    obtain ⟨i, hi'⟩ := (D.mark_zero R hx p s hs U c hc hz hu).mp h
    obtain rfl := hi i hi'
    exact ⟨D.mark_transverse R hx p s hs U c hc hu h,
      D.numerator_transverse he hY hZ i hi' hf (hgf.self_of_nhds.mp h)⟩
  obtain ⟨h₁, h₂, h₃⟩ := Division.analytic_value ha hg hgf hn
  refine ⟨_, h₁, h₂, h₃, ?_⟩
  by_cases h : (f₀) (D.a z) = 0
  · filter_upwards [hg.fderiv.continuousAt.eventually_ne (hn h).1] with v hv
    intro he'
    have ht : (f₀) =ᶠ[𝓝 v] (fun _ => 0) := he'.mono fun _ hy => not_not.mp hy
    exact hv ((ht.fderiv_eq (𝕜 := ℂ)).trans (fderiv_const_apply _))
  filter_upwards [hg.continuousAt.eventually_ne h] with v hv
  exact fun h' => h'.self_of_nhds hv

end Patch
end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
