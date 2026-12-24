import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCuspCutoffCost

/-! Green duality with a test vanishing near the puncture. -/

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

def shield (w : ℂ → ℝ) (j : ℕ) := w * annulus ((j : ℝ) + 1)

theorem shield_support (w : ℂ → ℝ) (j : ℕ) (hz : z ∈ tsupport (shield w j)) :
    z ∈ tsupport w ∧ z ≠ 0 := by
  refine ⟨?_, ?_⟩
  · exact tsupport_mul_subset_left (g := annulus ((j : ℝ) + 1)) hz
  intro h
  apply (notMem_tsupport_iff_eventuallyEq.mpr ?_) hz
  subst z
  filter_upwards [annulus_zero (by positivity : 0 < (j : ℝ) + 1)] with t ht
  rw [shield, Pi.mul_apply, ht, Pi.zero_apply, mul_zero]

theorem shield_green (hw : FibreIntegral.Test w)
    (hf : ∀ z ∈ tsupport w, z ≠ 0 → ∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ f y) (j : ℕ) :
    Integrable (fun z => shield w j z * dd f z) ∧
      (∫ z, shield w j z * dd f z) = ∫ z, f z * dd (shield w j) z := by
  have hs : FibreIntegral.Test (shield w j) :=
    ⟨hw.smooth.mul (annulus_smooth (by positivity)), hw.compact.mul_right⟩
  obtain ⟨g, hg, hk, he⟩ := Relative.local_extension hs.compact f (fun z hz =>
    hf z (shield_support w j hz).1 (shield_support w j hz).2)
  have hh : (fun z => shield w j z * dd f z) = fun z => shield w j z * dd g z := by
    funext z
    by_cases hz : z ∈ tsupport (shield w j)
    · rw [show dd g z = dd f z from Relative.congr _ (he z hz) _ _]
    rw [(notMem_tsupport_iff_eventuallyEq.mp hz).self_of_nhds, Pi.zero_apply, zero_mul, zero_mul]
  rw [hh, green_sym hs (show FibreIntegral.Test g from ⟨hg, hk⟩)]
  constructor
  · have hc : Continuous (dd g) := continuous_iff_continuousAt.mpr
      fun _ => (dd_cont hg.contDiffAt).continuousAt
    exact Continuous.integrable_of_hasCompactSupport (hs.smooth.continuous.mul hc)
      (hs.compact.mul_right (f' := dd g))
  apply integral_congr_ae
  filter_upwards with z
  by_cases hz : z ∈ tsupport (shield w j)
  · rw [(he z hz).self_of_nhds]
  rw [dd_outside hz, mul_zero, mul_zero]

theorem shield_outer (hw : FibreIntegral.Test w) (hr : 0 < r) :
    ∃ N : ℕ, ∀ j : ℕ, ∀ z ∈ tsupport w \ ball (0 : ℂ) r,
      dd (shield w (N + j)) z = dd w z := by
  let K₀ := tsupport w \ ball (0 : ℂ) r
  have hk : IsCompact K₀ := (show IsCompact (tsupport w) from hw.compact).diff isOpen_ball
  have hn (z : ℂ) (hz : z ∈ K₀) : z ≠ 0 := fun h => hz.2 (h.symm ▸ mem_ball_self hr)
  have hc : ContinuousOn logSquare K₀ :=
    fun z hz => (log_square_smooth (hn z hz)).continuousAt.continuousWithinAt
  obtain ⟨B, hB⟩ := hk.exists_bound_of_continuousOn hc
  obtain ⟨N, hN⟩ := exists_nat_gt B
  refine ⟨N, fun j z hz => ?_⟩
  let a := ((N + j : ℕ) : ℝ) + 1
  have ha : 0 < a := by unfold a; positivity
  have ht : ‖logSquare z / a‖ < 1 := by
    rw [norm_div, Real.norm_of_nonneg ha.le, div_lt_iff₀ ha]
    have hj : (N : ℝ) ≤ (N + j : ℕ) := by exact_mod_cast Nat.le_add_right N j
    unfold a
    linarith [hB z hz]
  have he := ((log_square_smooth (hn z hz)).continuousAt.div_const a).eventually (profile_one ht)
  apply Relative.congr
  filter_upwards [annulus_near a (hn z hz), he] with y hy hy'
  change w y * annulus a y = w y
  rw [hy]
  change w y * profile (logSquare y / a) = w y
  rw [show profile _ = 1 from hy', mul_one]

end Puncture
end Physical.Liouville
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
