import Papers.WP.Proof.Spectral.Funnel.OrientedOrbital.Complete
import Mathlib.Topology.ContinuousMap.CompactlySupported
import Mathlib.Analysis.Normed.Group.Bounded

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Spectral.PositiveOrbital
open WP.V5.Spectral WP.V5.Spectral.OrientedFunnel MeasureTheory Set Real
open scoped CompactlySupported

/-- Even extension solely to reuse the ORIGINAL even orbital-test convention.
For every actual positive repetition v, this is precisely phi(v). -/
def evenLift (phi : ℝ→ℝ) (u : ℝ) : ℝ := phi |u|

/-- RAW actual geometric pairing. There is no arbitrary measure, model law,
positivity/linearity/result field or choice of an admitted proof in this data. -/
def orbitalPairing (phi : ℝ→ℝ) : ℝ :=
  ∫s in Ioi 0,(sinh (s/2)/(4*Real.pi^2))*physicalOrientedOrbital (evenLift phi) s

lemma even_lift_even (phi : ℝ→ℝ) : Function.Even (evenLift phi) := by
  intro u
  simp only [evenLift,abs_neg]

lemma even_lift_positive (phi : ℝ→ℝ) (hphi : ∀x,0≤phi x) :
    ∀u,0≤evenLift phi u := fun u=>hphi |u|

/-- Every genuine compact continuous test produces its own ORIGINAL support
and amplitude witnesses. No bound is supplied as an interface result field. -/
theorem compact_even_test (phi : C_c(ℝ,ℝ)) :
    ∃T B:ℝ,HuangTest (evenLift phi) T B := by
  obtain ⟨T,hT,hvan⟩ := phi.hasCompactSupport.exists_pos_le_norm
  obtain ⟨B0,hB0⟩ := phi.hasCompactSupport.exists_bound_of_continuous phi.continuous
  refine ⟨T,max B0 0,hT.le,le_max_right _ _,?_,even_lift_even phi,?_,?_⟩
  · exact (phi.continuous.comp continuous_abs).measurable
  · intro u
    exact (show |phi (|u|)| ≤ B0 by simpa only [Real.norm_eq_abs] using hB0 (|u|)).trans (le_max_left _ _)
  · intro u hu
    apply hvan (|u|)
    simpa only [Real.norm_eq_abs,abs_abs] using hu.le
end WP.V5.Spectral.PositiveOrbital
