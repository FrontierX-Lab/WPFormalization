import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFluxPoint
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFatouBound

/-! An exhaustion with uniformly controlled energy rules out divergent trace mass. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set

variable {g n : ℕ} (hr : 2 < 2 * g + n)

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint
namespace Physical

local notation "V" => RealModel (WP.dimension g n)

open Pieces
local notation "Idx" => Index (families hr)
local notation "d₀" => WP.dimension g n

open Pieces.Moving Pieces.Moving.FibreIntegral SmoothCurves
open scoped Real
namespace Boundary

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume :
    Measure E)]
  {f η : E → ℝ} {s : Set E} {x : E} {B : ℝ}


theorem integrable_burden {a : Set E} (ha : MeasurableSet a) (has : a ⊆ s)
    (hf : ∀ x ∈ s, ContDiffAt ℝ ∞ f x) (hb : ∀ x ∈ s, ‖f x‖ ≤ B)
    (η : ℕ → E → ℝ) (he : ∀ j, ContDiff ℝ ∞ (η j)) (hk : ∀ j, HasCompactSupport (η j))
    (hs : ∀ j, tsupport (η j) ⊆ s) (ho : ∀ x ∈ a, ∀ᶠ j in atTop, η j x = 1)
    {R : E → ℝ} (hi : Integrable R) (hn : ∀ x, 0 ≤ R x)
    (hr : ∀ j, ∀ x ∈ tsupport (η j), ‖fderiv ℝ (η j) x‖ ^ 2 ≤ R x)
    (u v : E) (ht : ∀ x ∈ s, dir u (dir u f) x + dir v (dir v f) x ≤ 0) :
    IntegrableOn (burden f u v) a := by
  let C := 4 * (2 * B + 1) ^ 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2)
  let Z (j : ℕ) (w : E) := dir w (flux (η j) f B w)
  let r (j : ℕ) (x : E) := C * R x - 2 * (Z j u x + Z j v x)
  have hz (j : ℕ) (w : E) : Integrable (Z j w) ∧ (∫ x, Z j w x) = 0 :=
    flux_integral (he j) (hk j) (fun x hx => hf x (hs j hx)) B w
  have hp (j : ℕ) (x : E) (hx : x ∈ tsupport (η j)) :
      η j x ^ 2 * burden f u v x ≤ r j x :=
    flux_point (he j) (hf x (hs j hx)) (hb x (hs j hx)) u v (ht x (hs j hx)) (hr j x hx)
  refine fatou_bound ha ?_ r (C * ∫ x, R x) (fun j => (hi.const_mul C).sub
    (((hz j u).1.add (hz j v).1).const_mul 2)) ?_ ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable (fun x hx => ?_) ha
    have hd {k : E → ℝ} (h : ContDiffAt ℝ ∞ k x) (w : E) : ContDiffAt ℝ ∞ (dir w k) x :=
      (h.fderiv_right (show ∞ + 1 ≤ ∞ by simp)).clm_apply contDiffAt_const
    have h := hf x (has hx)
    exact ((((hd h u).pow 2).add ((hd h v).pow 2)).sub
      ((hd (hd h u) u).add (hd (hd h v) v))).continuousAt.continuousWithinAt
  · intro j x
    by_cases hx : x ∈ tsupport (η j)
    · exact le_trans (mul_nonneg (sq_nonneg _) (burden_nonneg (ht x (hs j hx)))) (hp j x hx)
    have hz' (w : E) : Z j w x = 0 := by
      unfold Z dir
      rw [(flux_off hx B f w).fderiv_eq]
      simp
    unfold r
    rw [hz', hz', add_zero, mul_zero, sub_zero]
    exact mul_nonneg (by unfold C; positivity) (hn x)
  · intro j
    unfold r
    have hi' : Integrable (fun x => 2 * (Z j u x + Z j v x)) :=
      ((hz j u).1.add (hz j v).1).const_mul 2
    rw [integral_sub (hi.const_mul C) hi',
      integral_const_mul, integral_const_mul, integral_add (hz j u).1 (hz j v).1,
      (hz j u).2, (hz j v).2, add_zero, mul_zero, sub_zero]
  intro x hx
  filter_upwards [ho x hx] with j hj
  have hx' : x ∈ tsupport (η j) := subset_closure
    (show x ∈ Function.support (η j) from fun h => one_ne_zero (hj.symm.trans h))
  simpa [hj, Real.norm_eq_abs, abs_of_nonneg (burden_nonneg (ht x (has hx)))] using hp j x hx'

end Boundary
end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
