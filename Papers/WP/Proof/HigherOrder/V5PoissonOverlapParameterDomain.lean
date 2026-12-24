import Papers.WP.Proof.HigherOrder.V5ActualSourceGaussianConclusions
import Papers.WP.Proof.HigherOrder.OriginPoissonParameterFamily

set_option maxHeartbeats 3600000
noncomputable section
namespace WP.HigherOrder.V5
open Set Filter WP.Analysis
open WP.V5.Task2.HigherOrder.Remaining WP.V5.Task2.HigherOrder.Remaining2
open WP.V5.Task2.HigherOrder.Remaining3
open scoped Topology

lemma source_origin_parameter_full_physical (p : ℕ) (Ω U : Set ℂ) (S Bc Yc : ℂ → ℂ)
    (hsource : OrdinaryMarkedSourceGerms p Ω U S Bc Yc) (Y : ℝ) (hY : Y ∈ Ico (0:ℝ) y₀) :
    originPoissonParameter S Y=(density Y/2:ℂ) := by
  by_cases hY0 : Y=0
  · subst Y
    rw [Complex.ofReal_zero,originPoissonParameter_zero,density_zero_value]
    norm_num
  have hYpos : 0 < Y := lt_of_le_of_ne hY.1 (Ne.symm hY0)
  have hx : XR Y ∈ Ioo (0:ℝ) xCritical := by
    refine ⟨?_,XR_strictMonoOn hY.2.le (by simp) hY.2⟩
    simpa only [XR_zero] using XR_strictMonoOn y₀_pos.le hY.2.le hYpos
  have hxU := hsource.2.2.2.1 (XR Y) ⟨hx.1.le,hx.2⟩
  have hSa := hsource.2.2.2.2.1 (XR Y:ℂ) hxU
  have hSr : (fun t : ℝ => S (t:ℂ))=ᶠ[𝓝 (XR Y)] (fun t : ℝ => (extractionS t:ℂ)) := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
    exact (hsource.2.2.2.2.2.2.2.2.2.2.2.2 t ⟨ht.1.le,ht.2⟩).1
  have he := (physical_phase_correction_of_trace S (XR Y) hx hSa hSr).1
  unfold originPoissonParameter
  rw [X_eq_ofReal_XR]
  change complexEuler S (XR Y:ℂ)= _
  rw [he]
  simp only [Psi,inverseY_eq_of_root (XR Y) Y hY.2.le rfl,Complex.ofReal_div,Complex.ofReal_ofNat]

lemma source_origin_parameter_analytic (p : ℕ) (Ω U : Set ℂ) (S Bc Yc : ℂ → ℂ)
    (hsource : OrdinaryMarkedSourceGerms p Ω U S Bc Yc) (z : ℂ) (hz : X z ∈ U) :
    AnalyticAt ℂ (originPoissonParameter S) z := by
  have hX : AnalyticAt ℂ X z := X_differentiable.analyticAt z
  exact hX.mul (((hsource.2.2.2.2.1 _ hz).deriv).comp (f := X) (x := z) hX)

/-- A single convex Poisson parameter neighborhood covers the entire source
switching segment; the source S/Bc/L/Z, nuStar and nu0 are unchanged. -/
lemma source_poisson_overlap_parameter_domain (p : ℕ)
    (Ω U : Set ℂ) (S Bc Yc : ℂ → ℂ) (ν0 νstar : ℝ)
    (hΩ : IsOpen Ω) (hcover : ∀ Y ∈ Icc (0:ℝ) y₀,(Y:ℂ) ∈ Ω)
    (hsource : OrdinaryMarkedSourceGerms p Ω U S Bc Yc) (hν : 0 < νstar) (hν0 : νstar < ν0) :
    ∃ ΩP : Set ℂ, IsOpen ΩP ∧ Convex ℝ ΩP ∧ ΩP ⊆ Ω ∧
      (∀ Y ∈ Icc (0:ℝ) (densityY (2*νstar)),(Y:ℂ) ∈ ΩP) ∧
      (∀ z ∈ ΩP,X z ∈ U ∧ ‖originPoissonParameter S z‖ < ν0) ∧
      (∀ Y ∈ Icc (0:ℝ) (densityY (2*νstar)),originPoissonParameter S Y=(density Y/2:ℂ)) := by
  let E : Set ℂ := {z | z ∈ Ω ∧ X z ∈ U ∧ ‖originPoissonParameter S z‖ < ν0}
  have hE : IsOpen E := by
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    have hμ := source_origin_parameter_analytic p Ω U S Bc Yc hsource z hz.2.1
    filter_upwards [hΩ.mem_nhds hz.1,
      X_differentiable.continuous.continuousAt.tendsto.eventually (hsource.1.mem_nhds hz.2.1),
      hμ.continuousAt.norm.tendsto.eventually (eventually_lt_nhds hz.2.2)] with w h1 h2 h3
    exact ⟨h1,h2,h3⟩
  have hEnd := densityY_spec (2*νstar) (by positivity)
  have hPhysical (Y : ℝ) (hY : Y ∈ Icc (0:ℝ) (densityY (2*νstar))) : Y ∈ Ico (0:ℝ) y₀ :=
    ⟨hY.1,hY.2.trans_lt hEnd.1.2⟩
  have hμtrace (Y : ℝ) (hY : Y ∈ Icc (0:ℝ) (densityY (2*νstar))) :
      originPoissonParameter S Y=(density Y/2:ℂ) :=
    source_origin_parameter_full_physical p Ω U S Bc Yc hsource Y (hPhysical Y hY)
  have hEcover (Y : ℝ) (hY : Y ∈ Icc (0:ℝ) (densityY (2*νstar))) : (Y:ℂ) ∈ E := by
    have hYp := hPhysical Y hY
    have hx : XR Y ∈ Ico (0:ℝ) xCritical :=
      ⟨XR_nonneg_interior Y hYp,XR_strictMonoOn hYp.2.le (by simp) hYp.2⟩
    refine ⟨hcover Y ⟨hY.1,hYp.2.le⟩,?_,?_⟩
    · rw [X_eq_ofReal_XR]
      exact hsource.2.2.2.1 _ hx
    · have hd0 := density_strictMonoOn.monotoneOn ⟨le_rfl,y₀_pos⟩ hYp hY.1
      rw [density_zero_value] at hd0
      have hd := density_strictMonoOn.monotoneOn hYp hEnd.1 hY.2
      rw [hEnd.2] at hd
      rw [hμtrace Y hY,norm_div,Complex.norm_of_nonneg hd0,Complex.norm_ofNat]
      exact (show density Y/2 ≤ νstar by linarith only [hd]).trans_lt hν0
  obtain ⟨ΩP,hΩP,hConv,hCoverP,hSub⟩ := gaussian_convex_segment_neighborhood 0 (densityY (2*νstar)) E hE hEcover
  exact ⟨ΩP,hΩP,hConv,(fun z hz => (hSub hz).1),hCoverP,(fun z hz => (hSub hz).2),hμtrace⟩

end WP.HigherOrder.V5
