import Papers.WP.Proof.Spectral.Huang.CauchyCutoff.Support

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency.types false
namespace WP.V5.Spectral.CauchyCutoff
open Set Filter MeasureTheory
open WP.V5.Task2.CriticalMoving
open scoped _root_.Topology Distributions

/-- The EXISTENTIAL cutoff in the original representation has no effect
on the actual value, including real points outside the distribution support.
This is proved, not added as a Cauchy-uniqueness assumption. -/
theorem cauchy_representation_unique_off_support (T : ComplexDistribution)
    (hc : IsCompact (Distribution.dsupport (fun phi : RealTest => T phi)))
    (B C : ℂ → ℂ) (hB : CauchyRepresentation T B) (hC : CauchyRepresentation T C) :
    EqOn B C (Complex.ofReal '' Distribution.dsupport (fun phi : RealTest => T phi))ᶜ := by
  intro v hv
  obtain ⟨chiB, RB, IB, hchiB, hvalsB, hvalB⟩ := hB v hv
  obtain ⟨chiC, RC, IC, hchiC, hvalsC, hvalC⟩ := hC v hv
  obtain ⟨UB, hUB, hSB, honeB⟩ := hchiB
  obtain ⟨UC, hUC, hSC, honeC⟩ := hchiC
  have hR : T RB = T RC := by
    apply pairing_congr_of_equal_near_support T hc RB RC
    intro x hx
    filter_upwards [hUB.mem_nhds (hSB hx), hUC.mem_nhds (hSC hx)] with y hyB hyC
    rw [(hvalsB y).1, (hvalsC y).1, honeB y hyB, honeC y hyC]
  have hI : T IB = T IC := by
    apply pairing_congr_of_equal_near_support T hc IB IC
    intro x hx
    filter_upwards [hUB.mem_nhds (hSB hx), hUC.mem_nhds (hSC hx)] with y hyB hyC
    rw [(hvalsB y).2, (hvalsC y).2, honeB y hyB, honeC y hyC]
  rw [hvalB, hvalC, hR, hI]

end WP.V5.Spectral.CauchyCutoff
