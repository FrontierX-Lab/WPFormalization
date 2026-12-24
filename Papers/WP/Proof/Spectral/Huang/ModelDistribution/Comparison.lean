import Papers.WP.Proof.Spectral.Huang.ModelDistribution.Distribution
import Papers.WP.Proof.Spectral.Huang.ActualResolvent.Cutoff

/-! Genuine compact-distribution subtraction and real resolvent comparison.
No Cauchy law, eta identity, or model distribution is supplied as a field. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency.types false
namespace WP.V5.Spectral.ModelDistribution
open MeasureTheory Set Complex Filter TopologicalSpace CriticalCountProof
open WP.V5.Task2.CriticalMoving ActualResolvent CauchyCutoff
open scoped _root_.Topology Distributions

lemma cauchy_value_of_real_test (T : ComplexDistribution) (C : ℂ → ℂ)
    (hC : CauchyRepresentation T C) (a v : ℝ) (ha : 0 ≤ a) (hv : a < v)
    (hs : Distribution.dsupport (fun phi : RealTest => T phi) ⊆ Icc 0 a)
    (chi R : RealTest) (U : Set ℝ) (hU : IsOpen U) (hIU : Icc 0 a ⊆ U)
    (hone : ∀ x ∈ U, chi x=1) (hR : ∀ x : ℝ, R x=chi x/(v-x)) : C (v : ℂ)=T R := by
  have hc := isCompact_Icc.of_isClosed_subset Distribution.isClosed_dsupport hs
  obtain ⟨chi0,R0,U0,hU0,hIU0,hone0,hR0,hC0⟩ := cauchy_value_real_resolvent T hc C hC a v ha hv hs
  rw [hC0]
  apply pairing_congr_of_equal_near_support T hc R0 R
  intro x hx
  filter_upwards [hU0.mem_nhds (hIU0 (hs hx)), hU.mem_nhds (hIU (hs hx))] with y hy0 hy
  rw [hR0, hR, hone0 y hy0, hone y hy]

lemma finite_model_difference_support (b : HuangBump) (S : ℝ) (T : ComplexDistribution)
    (hs : Distribution.dsupport (fun phi : RealTest => T phi) ⊆ Icc 0 (huangMultiplierA b)) :
    Distribution.dsupport (fun phi : RealTest => (T-finiteModelDistribution b S) phi) ⊆ Icc 0 (huangMultiplierA b) := by
  have hM := finite_model_distribution_support b S
  have hcT := isCompact_Icc.of_isClosed_subset Distribution.isClosed_dsupport hs
  have hcM := finite_model_distribution_compact b S
  have hv : Distribution.IsVanishingOn (fun phi : RealTest => (T-finiteModelDistribution b S) phi)
      (Icc 0 (huangMultiplierA b))ᶜ := by
    intro phi hphi
    change (T-finiteModelDistribution b S) phi=0
    rw [sub_apply]
    have hT0 := compact_distribution_vanishes_off_support T hcT phi
      (fun x hx hxs => hphi hx (hs hxs))
    have hM0 := compact_distribution_vanishes_off_support (finiteModelDistribution b S) hcM phi
      (fun x hx hxs => hphi hx ⟨by linarith [(hM hxs).1], (hM hxs).2⟩)
    change T phi=0 at hT0
    change finiteModelDistribution b S phi=0 at hM0
    rw [hT0,hM0,sub_self]
  intro x hx
  exact (Distribution.mem_dsupport_iff x).mp hx (Icc 0 (huangMultiplierA b)) hv isClosed_Icc

lemma finite_model_resolvent_test (b : HuangBump) (S v : ℝ)
    (chi R : RealTest) (U : Set ℝ) (hIU : Icc 0 (huangMultiplierA b) ⊆ U)
    (hone : ∀ x ∈ U, chi x=1) (hR : ∀ x : ℝ, R x=chi x/(v-x)) :
    finiteModelDistribution b S R = ∫ s : ℝ in Ioc 0 S,
      (FunnelLaplace.waistWeight s : ℂ)*((modelPoint b s : ℂ)/((v : ℂ)-(modelPoint b s : ℂ))) := by
  rw [finite_model_distribution_physical]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro s _hs
  have hx := model_point_mem b s
  dsimp only
  rw [hR, hone _ (hIU ⟨by linarith [hx.1],hx.2⟩)]
  push_cast
  ring

/-- A compact Cauchy transform of the genuine difference has exactly the
actual Cauchy value minus the full finite physical model at real infinity. -/
theorem finite_model_difference_cauchy (b : HuangBump) (S : ℝ)
    (T : ComplexDistribution) (C : ℂ → ℂ) (hC : CauchyRepresentation T C)
    (hs : Distribution.dsupport (fun phi : RealTest => T phi) ⊆ Icc 0 (huangMultiplierA b)) :
    ∃ B : ℂ → ℂ,
      CauchyRepresentation (T-finiteModelDistribution b S) B ∧
      DifferentiableOn ℂ B (Complex.ofReal '' Distribution.dsupport
        (fun phi : RealTest => (T-finiteModelDistribution b S) phi))ᶜ ∧
      (∀ U : Set ℂ, IsOpen U →
        (∃ F : ℂ → ℂ, DifferentiableOn ℂ F U ∧ ∀ z ∈ U, z.im ≠ 0 → F z=B z) →
        Distribution.IsVanishingOn (fun phi : RealTest => (T-finiteModelDistribution b S) phi)
          {x : ℝ | (x : ℂ) ∈ U}) ∧
      ∀ v : ℝ, huangMultiplierA b < v →
        B (v : ℂ)=C (v : ℂ) - ∫ s : ℝ in Ioc 0 S,
          (FunnelLaplace.waistWeight s : ℂ)*((modelPoint b s : ℂ)/((v : ℂ)-(modelPoint b s : ℂ))) := by
  have hsD := finite_model_difference_support b S T hs
  have hcD := isCompact_Icc.of_isClosed_subset Distribution.isClosed_dsupport hsD
  obtain ⟨B,hB,han,_hjump,hvan⟩ := compact_distribution_cauchy_jump (T-finiteModelDistribution b S) hcD
  refine ⟨B,hB,han,hvan,?_⟩
  intro v hv
  have ha : 0 ≤ huangMultiplierA b := by linarith [bump_multiplier_gt_one b]
  obtain ⟨chi,R,U,hU,hIU,hone,hR,hBeq⟩ :=
    cauchy_value_real_resolvent (T-finiteModelDistribution b S) hcD B hB (huangMultiplierA b) v ha hv hsD
  have hCeq := cauchy_value_of_real_test T C hC (huangMultiplierA b) v ha hv hs chi R U hU hIU hone hR
  rw [hBeq,sub_apply,← hCeq,finite_model_resolvent_test b S v chi R U hIU hone hR]

end WP.V5.Spectral.ModelDistribution
