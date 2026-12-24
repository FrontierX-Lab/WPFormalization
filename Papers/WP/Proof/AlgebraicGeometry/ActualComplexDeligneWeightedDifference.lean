import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneBlend

/-! Comparison of weighted and unweighted fibre integrals by their differences. -/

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



open Moving Moving.FibreIntegral Moving.FibreIntegral.Relative

local notation "U" => familyCover S R hx he hY hZ
local notation "L" i => Patch.sheet (S.patch i) R hx he hY hZ

local notation "I" i => Patch.i (S.patch i)
local notation "K" i => closedBall (0 : ℂ) (Disk.r (S.disk i))


open Relative.Density

open MeasureTheory

theorem weighted_difference {α : Type} [Fintype α]
    (b w f g h : α → ℂ → ℝ) (hb : ∀ i, Continuous (b i)) (hk : ∀ i, HasCompactSupport (b i))
    (hw : ∀ i, Continuous (w i)) (hf : ∀ i, Continuous (f i)) (hg : ∀ i, Continuous (g i))
    (hh : ∀ i, Continuous (h i))
    (he : (∑ i, ∫ z, b i z * h i z) = ∑ i, ∫ z, b i z * f i z)
    (hp : ∀ i z, b i z ≠ 0 → h i z - f i z = w i z * (g i z - f i z)) :
    (∑ i, ∫ z, (w i z * b i z) * g i z) = ∑ i, ∫ z, (w i z * b i z) * f i z := by
  rw [← sub_eq_zero,← sub_self (∑ i, ∫ z, b i z * f i z),← he]
  conv_rhs => rhs; rw [he]
  rw [← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hi (p : ℂ → ℝ) (hc : Continuous p) :
      Integrable (fun z => b i z * p z) :=
    ((hb i).mul hc).integrable_of_hasCompactSupport (hk i).mul_right
  have hj (p : ℂ → ℝ) (hc : Continuous p) :
      Integrable (fun z => (w i z * b i z) * p z) :=
    (((hw i).mul (hb i)).mul hc).integrable_of_hasCompactSupport (hk i).mul_left.mul_right
  rw [← integral_sub (hj _ (hg i)) (hj _ (hf i)),← integral_sub (hi _ (hh i)) (hi _ (hf i))]
  apply integral_congr_ae
  filter_upwards with z
  by_cases hz : b i z = 0
  · simp [hz]
  rw [← mul_sub,← mul_sub,hp i z hz]
  ring

end System
end Fibre
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
