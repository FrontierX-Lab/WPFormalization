import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckCycleCharacter
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckCycleComplexMean

/-! A period-independent first Fourier coefficient with the positive character. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Function Filter Metric MeasureTheory
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles
open Physical.Surgery


def selectPeriod (f : ℝ → ℂ) := Classical.epsilon (fun k : ℕ => 0 < k ∧ Periodic f (k : ℝ))

def firstMode (f : ℝ → ℂ) :=
  (∫ s in (0 : ℝ)..(selectPeriod f : ℝ), demod f s) / ((selectPeriod f : ℝ) : ℂ)

theorem firstMode_eq {f : ℝ → ℂ} (hf : Continuous f) {k : ℕ} (hk : 0 < k)
    (hp : Periodic f (k : ℝ)) :
    firstMode f = (∫ s in (0 : ℝ)..(k : ℝ), demod f s) / ((k : ℝ) : ℂ) := by
  have h : 0 < selectPeriod f ∧ Periodic f (selectPeriod f : ℝ) :=
    Classical.epsilon_spec (show ∃ i : ℕ, 0 < i ∧ Periodic f (i : ℝ) from ⟨k,hk,hp⟩)
  exact unique_integral_complex (demod_continuous hf) (by exact_mod_cast h.1)
    (by exact_mod_cast hk) (demod_period h.2) (demod_period hp)

theorem firstMode_shift {f : ℝ → ℂ} (hf : Continuous f) {k : ℕ} (hk : 0 < k)
    (hp : Periodic f (k : ℝ)) (t : ℝ) :
    firstMode (fun s => f (s + t)) = firstMode f * wave t := by
  have h (s : ℝ) : demod (fun s => f (s+t)) s = demod f (s+t) * wave t := by
    rw [demod,demod,wave_add]
    field_simp [wave_ne]
  have h' : Periodic (fun s => f (s+t)) (k : ℝ) := fun s => by
    change f (s + k + t) = f (s+t)
    rw [add_right_comm,hp (s+t)]
  have hc : Continuous (fun s => f (s+t)) := hf.comp (continuous_id.add continuous_const)
  rw [firstMode_eq hc hk h',
    firstMode_eq hf hk hp]
  simp_rw [h]
  rw [intervalIntegral.integral_mul_const,shift_integral_complex (demod_period hp)]
  ring

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles
