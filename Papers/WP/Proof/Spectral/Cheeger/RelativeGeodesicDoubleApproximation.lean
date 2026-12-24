import Papers.WP.Proof.Spectral.ActualGeneralCuspNorm.Source
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicDoubleRestriction
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicSmoothLipschitz

/-! Smooth test approximation on the actual finite cut from a finite-energy
extension on its canonical even double. All error norms are taken in the
original cut's area and weak gradient. -/

noncomputable section
set_option autoImplicit false

namespace WP.Spectral.RelativeGeodesic

open Filter MeasureTheory Set
open scoped _root_.Topology ENNReal NNReal UpperHalfPlane MatrixGroups
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain FiniteCut
open WP.V5.Stage1.FermiCollar WP.V5.Stage1.FermiCollar.ClassicalTargets
open WP.V5.Task2.CriticalMoving WP.V5.DenseSpectral

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  (hf : OrbitSurface.area Δ univ ≠ ⊤) (F : Finset (Classes.Primitive Δ))
  (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
    (Ico 0 (Classes.length Δ c)))
  (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
  (z : ℍ) (hz : z ∈ cutOpen Δ F)

local notation "Γ" => pieceGroup Δ F z
local notation "C" => pieceDomain Δ F z
local notation "E" => finiteCutEvenGroup Δ F z hz
local notation "hI" => pieceDomain_interior_nonempty Δ F z hz
local notation "ι" => finiteCutEvenIncludePoint Δ hf F hs hd z hz
local notation "μ" => canonicalArea Γ C

/-- Restrict compact smooth approximants of any finite-energy extension on
the actual double. On the finite cut the restrictions are compact, smooth
in the interior, and Lipschitz in each real coordinate. Both their L²
errors and weak-energy errors tend to zero in the original domain.
Keep each original smooth double test for use in the regular-value argument. -/
theorem finiteCut_smooth_approximation_with_double_tests :
    letI := finiteCutEven_discrete Δ F hs hd z hz
    letI := finiteCutEven_free Δ F hs hd z hz
    ∀ (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph E))
      (v : OrbitSurface E → ℂ) (hv : MemLp v 2 (OrbitSurface.area E)),
      weakEnergy E v < ⊤ →
      ∃ fs : ℕ → Space Γ C → ℂ,
        (∀ n, HasCompactSupport (fs n) ∧ MemLp (fs n) 2 μ ∧
          ContDiffOn ℝ 1 (domainPlaneLift Γ C hI (fs n)) (planeInterior C) ∧
          domainWeakEnergy Γ C hI (fs n) < ⊤ ∧
          ∃ K : ℝ≥0, LipschitzWith K (fun p => (fs n p).re) ∧
            LipschitzWith K (fun p => (fs n p).im)) ∧
        Tendsto (fun n => eLpNorm (fun p : Space Γ C => v (ι p) - fs n p) 2 μ) atTop (𝓝 0) ∧
        Tendsto (fun n => domainWeakEnergy Γ C hI (fun p : Space Γ C => v (ι p) - fs n p)) atTop (𝓝 0) ∧
        ∀ n, ∃ U : OrbitSurface E → ℂ,
          ContDiffOn ℝ (⊤ : ℕ∞) (ActualPDE.zeroExtendedLift E U) ActualPDE.upperHalfPlaneSet ∧
          fs n = U ∘ ι := by
  let := finiteCutEven_discrete Δ F hs hd z hz
  let := finiteCutEven_free Δ F hs hd z hz
  intro hG v hv hE
  have hvForm : ActualDualEnergy.energy E hG (hv.toLp v) < ⊤ := by
    rwa [ApprovedClassical.actual_form_dictionary E hG v hv]
  obtain ⟨U, hU, hcompact, hfinite, hmass, herror, _⟩ :=
    WP.V5.Spectral.GeneralCuspNorm.actual_original_finite_energy_compact_approximation E hG
      (hv.toLp v) hvForm
  let fs : ℕ → Space Γ C → ℂ := fun n => U n ∘ ι
  refine ⟨fs, ?_, ?_, ?_, fun n => ⟨U n, (hU n).1, rfl⟩⟩
  · intro n
    have hreg := finiteCutEven_restrict_compact_C1 Δ hf F hs hd z hz (U n)
      (hU n) (hcompact n)
    have hfin : weakEnergy E (U n) < ⊤ := by
      rw [← ApprovedClassical.actual_form_dictionary E hG (U n) (hU n).2]
      exact hfinite n
    refine ⟨hreg.1, hreg.2.1, hreg.2.2,
      (finiteCutEven_restrict_weakEnergy_le Δ hf F hs hd z hz (U n)).trans_lt hfin,
      finiteCutEven_real_imag_restrictions_lipschitz Δ hf F hs hd z hz
        (U n) ?_ (hcompact n)⟩
    exact (hU n).1.of_le (by simp)
  · have hsub : Tendsto (fun n => hv.toLp v - (hU n).2.toLp (U n)) atTop (𝓝 0) := by
      simpa only [sub_self] using (tendsto_const_nhds (x := hv.toLp v)).sub hmass
    have hnorm : Tendsto (fun n => eLpNorm (v - U n) 2 (OrbitSurface.area E))
        atTop (𝓝 0) := by
      have hh := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hsub.norm
      have hnormEq (n : ℕ) : ENNReal.ofReal ‖hv.toLp v - (hU n).2.toLp (U n)‖ =
          eLpNorm (v - U n) 2 (OrbitSurface.area E) := by
        rw [← MemLp.toLp_sub hv (hU n).2, ofReal_norm]
        exact Lp.enorm_toLp (hv.sub (hU n).2)
      change Tendsto (fun n => ENNReal.ofReal ‖hv.toLp v - (hU n).2.toLp (U n)‖)
        atTop (𝓝 (ENNReal.ofReal ‖(0 : ActualOperator.H E)‖)) at hh
      simpa only [hnormEq, norm_zero, ENNReal.ofReal_zero] using hh
    apply tendsto_const_nhds.squeeze hnorm (fun _ => bot_le)
    intro n
    exact finiteCutEven_restrict_eLpNorm_le Δ hf F hs hd z hz (v - U n)
      ((hv.sub (hU n).2).aestronglyMeasurable)
  · have he n : weakEnergy E (v - U n) =
        ActualDualEnergy.energy E hG (hv.toLp v - (hU n).2.toLp (U n)) := by
      rw [← MemLp.toLp_sub hv (hU n).2]
      exact (ApprovedClassical.actual_form_dictionary E hG (v - U n) (hv.sub (hU n).2)).symm
    have hWeak : Tendsto (fun n => weakEnergy E (v - U n)) atTop (𝓝 0) := by
      simpa only [he] using herror
    exact tendsto_const_nhds.squeeze hWeak (fun _ => bot_le) (fun n =>
      finiteCutEven_restrict_weakEnergy_le Δ hf F hs hd z hz (v - U n))

/-- Restrict compact smooth approximants of any finite-energy extension on
the actual double. On the finite cut the restrictions are compact, smooth
in the interior, and Lipschitz in each real coordinate. Both their L²
errors and weak-energy errors tend to zero in the original domain. -/
theorem finiteCut_smooth_approximation_of_double_extension :
    letI := finiteCutEven_discrete Δ F hs hd z hz
    letI := finiteCutEven_free Δ F hs hd z hz
    ∀ (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph E))
      (v : OrbitSurface E → ℂ) (hv : MemLp v 2 (OrbitSurface.area E)),
      weakEnergy E v < ⊤ →
      ∃ fs : ℕ → Space Γ C → ℂ,
        (∀ n, HasCompactSupport (fs n) ∧ MemLp (fs n) 2 μ ∧
          ContDiffOn ℝ 1 (domainPlaneLift Γ C hI (fs n)) (planeInterior C) ∧
          domainWeakEnergy Γ C hI (fs n) < ⊤ ∧
          ∃ K : ℝ≥0, LipschitzWith K (fun p => (fs n p).re) ∧
            LipschitzWith K (fun p => (fs n p).im)) ∧
        Tendsto (fun n => eLpNorm (fun p : Space Γ C => v (ι p) - fs n p) 2 μ) atTop (𝓝 0) ∧
        Tendsto (fun n => domainWeakEnergy Γ C hI (fun p : Space Γ C => v (ι p) - fs n p)) atTop (𝓝 0) := by
  let := finiteCutEven_discrete Δ F hs hd z hz
  let := finiteCutEven_free Δ F hs hd z hz
  intro hG v hv hE
  obtain ⟨fs, hfs, hL2, hEnergy, _⟩ :=
    finiteCut_smooth_approximation_with_double_tests Δ hf F hs hd z hz hG v hv hE
  exact ⟨fs, hfs, hL2, hEnergy⟩

end WP.Spectral.RelativeGeodesic
