import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPStokesShell

/-! The signed angular mass is two pi and its total variation is bounded. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter MeasureTheory Set Metric InnerProductSpace
open scoped ContDiff Topology Real

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.PuncturedStokes

open ComplexEtale.Pieces.Moving ComplexEtale.Pieces.Moving.FibreIntegral Plane
open Physical.Liouville.Puncture

local notation "Ω" => ℂ → ℂ →L[ℝ] ℝ

local notation "P₀" => Physical.Liouville.Puncture.profile
local notation "A" n:max => annulus ((n : ℝ) + 1)
local notation "U" => ball (0 : ℂ) 1

def radial (m : ℕ) : ℂ → ℝ := shell ((m : ℝ) + 1) (deriv P₀)

theorem radial_mass (m : ℕ) : (∫ z in U, radial m z) = 2 * π := by
  have hp : P₀ 0 = 1 := (profile_one (x := 0) (by simp)).self_of_nhds
  rw [radial, shell_integral (by positivity), ← integral_Iic_eq_integral_Iio,
    HasCompactSupport.integral_Iic_deriv_eq (profile_smooth.of_le (by simp)) profile_support, hp,
    mul_one]

theorem radial_int (m : ℕ) : IntegrableOn (radial m) U := by
  apply Integrable.of_integral_ne_zero
  rw [radial_mass]
  positivity

theorem radial_abs : ∃ B : ℝ, 0 < B ∧ ∀ m, (∫ z in U, |radial m z|) ≤ B := by
  let C := 2 * π * ∫ t in Iio 0, |deriv P₀ t|
  refine ⟨|C| + 1, by positivity, fun m => ?_⟩
  have h : (fun z => |radial m z|) =
      shell ((m : ℝ) + 1) (fun t => |deriv P₀ t|) := by
    funext z
    unfold radial shell
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 / (((m : ℝ) + 1) * ‖z‖ ^ 2))]
  rw [h, shell_integral (by positivity)]
  exact (le_abs_self C).trans (le_add_of_nonneg_right zero_le_one)

theorem radial_away {L : Set ℂ} (hc : IsCompact L) (hz : 0 ∉ L) :
    ∀ᶠ m in atTop, ∀ z ∈ L, radial m z = 0 := by
  filter_upwards [annulus_away hc hz] with m h
  intro z h'
  have hn : z ≠ 0 := fun he => hz (he ▸ h')
  have he : A m =ᶠ[𝓝 z] fun _ => 1 := h z h'
  have he' : exterior (A m) angular z = 0 := (exterior_constant he angular).self_of_nhds
  rw [radial_exterior _ _ hn, angular_tangent hn, mul_one] at he'
  exact he'

theorem radial_vanish {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m in atTop, ∀ z ∈ U, z ∉ ball (0 : ℂ) ε → radial m z = 0 := by
  have hc := (isCompact_closedBall (0 : ℂ) 1).diff
    (show IsOpen (ball (0 : ℂ) ε) from isOpen_ball)
  filter_upwards [radial_away hc (fun h => h.2 (mem_ball_self hε))] with m h
  exact fun z hz he => h z ⟨ball_subset_closedBall hz, he⟩

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.PuncturedStokes
