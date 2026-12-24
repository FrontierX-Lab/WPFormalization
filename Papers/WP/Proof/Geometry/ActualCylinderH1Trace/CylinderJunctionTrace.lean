import Papers.WP.Proof.Geometry.ActualCylinderH1Trace.PeriodicLocalL2
import Papers.WP.Proof.Spectral.WeakGradientLocalL2.Pairing

/-! A periodic trace discrepancy tending to zero in the original cell has vanishing compact test pairings. -/

noncomputable section
set_option autoImplicit false

open Set Filter MeasureTheory Function
open scoped ENNReal Topology

namespace WP.V5.Stage1.FermiCollar

open ClassicalTargets

private theorem unit_strip_angle_projection (S : Set ℝ) :
    MeasurePreserving (Prod.snd : Plane → ℝ)
      (volume.restrict (Ioo (0 : ℝ) 1 ×ˢ S)) (volume.restrict S) := by
  haveI : IsProbabilityMeasure ((volume : Measure ℝ).restrict (Ioo 0 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; simp⟩
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  exact measurePreserving_snd

theorem tendsto_cylinder_trace_pairing_zero {v : ℕ → ℝ → ℂ}
    (hv : ∀ n, Continuous (v n)) (hp : ∀ n, Function.Periodic (v n) 1)
    (h : Tendsto (fun n => eLpNorm (v n) 2 circleMeasure) atTop (𝓝 0))
    {ψ : ℝ → ℝ} (hψ : Continuous ψ) (hc : HasCompactSupport ψ) :
    Tendsto (fun n => ∫ θ : ℝ, v n θ * (ψ θ : ℂ)) atTop (𝓝 0) := by
  let S := tsupport ψ
  let K : Set Plane := Ioo (0 : ℝ) 1 ×ˢ S
  let F (n : ℕ) : Plane → ℂ := v n ∘ Prod.snd
  have hP : MeasurePreserving (Prod.snd : Plane → ℝ) (cylinderMeasure 0 1) circleMeasure :=
    unit_strip_angle_projection (Icc 0 1)
  have hPS : MeasurePreserving (Prod.snd : Plane → ℝ) (volume.restrict K) (volume.restrict S) :=
    unit_strip_angle_projection S
  have hFper (n : ℕ) : cylinderPeriodic (F n) := fun _ θ => hp n θ
  have hLp (n : ℕ) : MemLp (v n) 2 circleMeasure := by
    exact (memLp_two_iff_integrable_sq_norm (hv n).aestronglyMeasurable).mpr
      (((hv n).norm.pow 2).continuousOn.integrableOn_compact isCompact_Icc)
  have hFL (n : ℕ) : MemLp (F n) 2 (cylinderMeasure 0 1) := (hLp n).comp_measurePreserving hP
  have hFK : Bornology.IsBounded (Prod.snd '' K) := hc.isBounded.subset (by
    rintro θ ⟨p, hp, rfl⟩
    exact hp.2)
  have hK : K ⊆ openCylinder 0 1 := fun _ hp => hp.1
  have hFconv : Tendsto (fun n => eLpNorm (F n) 2 (cylinderMeasure 0 1)) atTop (𝓝 0) := by
    simpa only [F, eLpNorm_comp_measurePreserving (hLp _).aestronglyMeasurable hP] using h
  have hFconvK := tendsto_periodic_eLpNorm_bounded_strip hFK hK hFper hFL hFconv
  let hF' (n : ℕ) := periodic_memLp_bounded_strip hFK hK (hFper n) (hFL n)
  let G : Plane → ℝ := ψ ∘ Prod.snd
  have hPsi : MemLp (fun θ => (ψ θ : ℂ)) 2 (volume.restrict S) := by
    have hp₁ : Continuous (fun θ => (ψ θ : ℂ)) := Complex.continuous_ofReal.comp hψ
    exact (memLp_two_iff_integrable_sq_norm hp₁.aestronglyMeasurable).mpr
      ((hp₁.norm.pow 2).continuousOn.integrableOn_compact hc)
  have hG : MemLp (fun p => (G p : ℂ)) 2 (volume.restrict K) := hPsi.comp_measurePreserving hPS
  have h0 : MemLp (0 : Plane → ℂ) 2 (volume.restrict K) := MemLp.zero
  have hL := tendsto_iff_edist_tendsto_0.mpr (by
    simpa only [Lp.edist_toLp_toLp, sub_zero] using hFconvK :
    Tendsto (fun n => edist ((hF' n).toLp (F n)) (h0.toLp 0)) atTop (𝓝 0))
  have hPair := WP.V5.Spectral.WeakL2Closed.test_pairing_tendsto _ F 0 hF' h0 hL G hG
  have hEq (n : ℕ) : (∫ p, F n p * (G p : ℂ) ∂volume.restrict K) = ∫ θ, v n θ * (ψ θ : ℂ) := by
    let q (θ : ℝ) := v n θ * (ψ θ : ℂ)
    have hq : Continuous q := (hv n).mul (Complex.continuous_ofReal.comp hψ)
    have hqA : AEStronglyMeasurable q (Measure.map Prod.snd (volume.restrict K)) :=
      hq.aestronglyMeasurable
    change (∫ p, q p.2 ∂volume.restrict K) = ∫ θ, q θ
    rw [← integral_map hPS.aemeasurable hqA, hPS.map_eq]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun θ hθ => by
      simp [q, image_eq_zero_of_notMem_tsupport hθ]
  simpa only [hEq, Pi.zero_apply, zero_mul, integral_zero] using hPair

end WP.V5.Stage1.FermiCollar
