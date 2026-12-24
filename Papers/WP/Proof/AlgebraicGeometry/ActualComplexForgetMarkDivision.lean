import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetMarkValue
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetDivisionValue
/-! Use the true marking ideal as denominator in the source atlas. -/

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

include hc in
theorem mark_near {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) D.disk.r)
    (hu : ⊤ ≤ (t) (D.a z) ⁻¹ᵁ U.val) :
    ∀ᶠ v in 𝓝 (D.a z), (f₀) v = 0 ↔
      ∃ i, (t) v = ((t) v ≫ (G).prestable.projection) ≫ (G).prestable.marks i := by
  let _ := Deligne.Adjunction.separated G
  filter_upwards [D.lifted_open R hx p s hs hz hu] with v hv
  rw [markValue, reading_eq c hv]
  exact test G ((t) v) U hv c hc

include hc in
theorem mark_division {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) D.disk.r)
    (hu : ⊤ ≤ (t) (D.a z) ⁻¹ᵁ U.val)
    (hi : ∀ i, D.disk.point z = (C₀).prestable.marks i → z = 0)
    {f : Model e → ℂ} (hf : AnalyticAt ℂ f (D.a z))
    (he : ∀ᶠ v in 𝓝 (D.a z), f v = 0 ↔
      ∃ i, (t) v = ((t) v ≫ (G).prestable.projection) ≫ (G).prestable.marks i)
    (hn : ∀ i, D.disk.point 0 = (C₀).prestable.marks i → fderiv ℂ f (D.a 0) ≠ 0) :
    AnalyticAt ℂ (Division.value f (f₀)) (D.a z) ∧ Division.value f (f₀) (D.a z) ≠ 0 ∧
      ∀ᶠ v in 𝓝 (D.a z), f v = (f₀) v * Division.value f (f₀) v := by
  have hg : AnalyticAt ℂ (f₀) (D.a z) := D.reading_analytic R hx p s hs c hz hu
  refine Division.analytic_value hf hg ?_ ?_
  · filter_upwards [D.mark_near R hx p s hs U c hc hz hu, he] with v hv hv'
    exact hv.trans hv'.symm
  · intro h
    obtain ⟨i, hi'⟩ := (D.mark_zero R hx p s hs U c hc hz hu).mp h
    obtain rfl := hi i hi'
    exact ⟨D.mark_transverse R hx p s hs U c hc hu h, hn i hi'⟩

end Patch
end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
