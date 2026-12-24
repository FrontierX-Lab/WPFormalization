import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCuspShieldBound
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFatouBound

/-! An integrable upper bound gives absolute integrability across the puncture. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Filter Metric Set InnerProductSpace Laplacian
open scoped ContDiff Topology

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale.Pieces.Moving ComplexEtale.Pieces.Moving.FibreIntegral
namespace Physical.Liouville
namespace Puncture

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f g : ℂ → ℝ} {x : ℂ} {r : ℝ}

local notation "D" r:max => closedBall (0 : ℂ) r
local notation "S" r:max => sphere (0 : ℂ) r

variable {a : E} {s : ℝ} {u v : E × ℂ → ℝ}
local notation "K" => ball a s


open MeasureTheory Boundary
open scoped Real
open Plane

variable {w : ℂ → ℝ} {z : ℂ}

theorem shield_off (N : ℕ) (hw : z ≠ 0) :
    ∀ᶠ j : ℕ in atTop, shield w (N + j) =ᶠ[𝓝 z] w := by
  have ht : Tendsto (fun j : ℕ => N + j) atTop atTop := tendsto_atTop_mono
    (f := id) (fun j => Nat.le_add_left j N) tendsto_id
  filter_upwards [ht.eventually (annulus_eventually hw)] with j hj
  filter_upwards [hj] with t ht'
  exact (congrArg (w t * ·) ht').trans (mul_one _)

theorem no_origin : ∀ᵐ z : ℂ, z ≠ 0 := by
  rw [ae_iff]
  simpa only [not_not, Set.ofPred_eq_eq_singleton] using
    (measure_singleton (μ := volume) (0 : ℂ))

theorem upper_green (hw : FibreIntegral.Test w)
    (hf : ∀ z ∈ tsupport w, z ≠ 0 → ∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ f y)
    (hi : ∃ r > 0, IntegrableOn (fun z => (radialScale z)⁻¹ * f z) (ball (0 : ℂ) r))
    (hg : Integrable g) (hs : ∀ z, z ≠ 0 → w z * dd f z ≤ g z) :
    Integrable (fun z => w z * dd f z) := by
  obtain ⟨N, H, hH, hh⟩ := shield_bound hw hf hi
  let A := fun z => H z + 2 * ‖g z‖
  let B := fun j z => f z * dd (shield w (N + j)) z
  let C := fun j z => shield w (N + j) z * dd f z
  let T := fun j z => A z + B j z - C j z
  have hA : Integrable A := hH.add (hg.norm.const_mul _)
  have hB (j) : Integrable (B j) := shield_right hw hf _
  have hC (j) : Integrable (C j) := (shield_green hw hf _).1
  have h₁ (j z) : -B j z ≤ H z := (neg_le_abs _).trans (hh j z)
  have h₂ (j z) : C j z ≤ ‖g z‖ := by
    by_cases hz : z = 0
    · subst z
      simp [C, shield, annulus]
    obtain ⟨ha, hb⟩ := annulus_range (((N + j : ℕ) : ℝ) + 1) z
    unfold C shield
    rw [Pi.mul_apply, mul_right_comm]
    exact (mul_le_mul_of_nonneg_right ((hs z hz).trans (le_abs_self _)) ha).trans
      (mul_le_of_le_one_right (abs_nonneg _) hb)
  have ht : IntegrableOn (fun z => w z * dd f z) ({0} : Set ℂ)ᶜ := by
    have hem := (measurableSet_singleton (0 : ℂ)).compl
    refine fatou_bound hem ?_ T (∫ z, A z)
      (fun j => (hA.add (hB j)).sub (hC j)) ?_ ?_ ?_
    · apply ContinuousOn.aestronglyMeasurable _ hem
      intro z hz
      by_cases hz' : z ∈ tsupport w
      · exact (hw.smooth.continuous.continuousAt.mul
          (dd_cont (hf z hz' hz).self_of_nhds).continuousAt).continuousWithinAt
      apply ContinuousAt.continuousWithinAt
      apply (continuousAt_const (y := (0 : ℝ))).congr
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hz']
        with y hy
      rw [show w y = 0 from hy, zero_mul]
    · intro j z
      unfold T A
      linarith [h₁ j z, h₂ j z, norm_nonneg (g z)]
    · intro j
      have he : (∫ z, C j z) = ∫ z, B j z := (shield_green hw hf _).2
      unfold T
      have hd : Integrable (fun z => A z + B j z) := hA.add (hB j)
      rw [integral_sub hd (hC j), integral_add hA (hB j), he, add_sub_cancel_right]
    intro z hz
    filter_upwards [shield_off (w := w) N hz] with j hj
    have he : C j z = w z * dd f z := congrArg (· * dd f z) hj.self_of_nhds
    rw [← he, Real.norm_eq_abs, abs_le]
    unfold T A
    constructor <;> linarith [h₁ j z, h₂ j z, norm_nonneg (g z)]
  have he : ({0} : Set ℂ)ᶜ =ᵐ[volume] univ :=
    no_origin.mono fun _ hz => propext (iff_of_true hz (mem_univ _))
  rwa [IntegrableOn, Measure.restrict_congr_set he, Measure.restrict_univ] at ht

theorem sub_green (hw : FibreIntegral.Test w) (hw0 : ∀ z, 0 ≤ w z)
    (hf : ∀ z ∈ tsupport w, z ≠ 0 → ∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ f y)
    (hi : ∃ r > 0, IntegrableOn (fun z => (radialScale z)⁻¹ * f z) (ball (0 : ℂ) r))
    (hs : ∀ z ∈ tsupport w, z ≠ 0 → dd f z ≤ 0) :
    Integrable (fun z => w z * dd f z) := by
  apply upper_green hw hf hi (g := fun _ => 0) (integrable_zero _ _ _)
  intro z hz
  by_cases ht : z ∈ tsupport w
  · exact mul_nonpos_of_nonneg_of_nonpos (hw0 z) (hs z ht hz)
  rw [(notMem_tsupport_iff_eventuallyEq.mp ht).self_of_nhds, Pi.zero_apply, zero_mul]

end Puncture
end Physical.Liouville
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
