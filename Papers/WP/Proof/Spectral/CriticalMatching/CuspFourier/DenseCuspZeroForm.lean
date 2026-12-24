import Papers.WP.Proof.Spectral.CriticalMatching.CuspFourier.AnnularFourierIntegral
import Papers.WP.Proof.Geometry.ActualFermiNeumann.ApprovedDictionaries

/-! The actual cusp-zero weak form in Appendix R of v5. The cutoff concerns
physical height in a period-one chart of the original surface. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace WP.V5.Stage1.DenseCuspZero

open Filter MeasureTheory Set
open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving
open WP.V5.Stage1.CuspFourier WP.V5.Stage1.FermiCollar.ClassicalTargets
open scoped UpperHalfPlane MatrixGroups ENNReal

variable {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- The physical period-one means vanish only above the specified cutoff.
Slice integrability is included to distinguish genuine averages from the
Bochner integral's default value. It follows from surface L² below. -/
def HasZeroTailMeans (C : Cusps.CuspAtlas Γ) (b : ℝ)
    (f : ActualPDE.Surface Γ → ℂ) : Prop :=
  ∀ j, ∀ᵐ y ∂(volume : Measure ℝ).restrict (Ici b⁻¹),
    Integrable (fun x => Cusps.pullback C f j x y) Cusps.horocycleMeasure ∧
    (∫ x, Cusps.pullback C f j x y ∂Cusps.horocycleMeasure) = 0

/-- The paper's weak domain, using genuine L² classes. Both the weak
energy and the tail means are tested on the same surface representative. -/
def formDomain (C : Cusps.CuspAtlas Γ) (b : ℝ) : Set (ActualPDE.L2Space Γ) :=
  {u | ∃ f : ActualPDE.Surface Γ → ℂ, ∃ hf : MemLp f 2 (ActualPDE.surfaceArea Γ),
    hf.toLp f = u ∧ weakEnergy Γ f < ⊤ ∧ HasZeroTailMeans C b f}

/-- Literal mass with the original surface area measure. -/
def squareMass (f : ActualPDE.Surface Γ → ℂ) (S : Set (ActualPDE.Surface Γ)) : ℝ≥0∞ :=
  ∫⁻ x in S, ENNReal.ofReal (‖f x‖ ^ 2) ∂ActualPDE.surfaceArea Γ

/-- The infimum of the Rayleigh ratios of the actual cusp-zero weak form.
The infimum is over nonzero L² classes. -/
def eta (C : Cusps.CuspAtlas Γ) (b : ℝ) : ℝ≥0∞ :=
  ⨅ (f : ActualPDE.Surface Γ → ℂ) (hf : MemLp f 2 (ActualPDE.surfaceArea Γ)),
    ⨅ (_ : hf.toLp f ≠ 0) (_ : weakEnergy Γ f < ⊤) (_ : HasZeroTailMeans C b f),
      weakEnergy Γ f / squareMass f univ

/-- For actual L² functions almost every slice of each full physical tail
is integrable. Local Fubini on bounded bands suffices, since the bands
exhaust the tail. -/
theorem tail_slices_integrable (C : Cusps.CuspAtlas Γ) (b : ℝ)
    (hdeep : 1 / (2 * Real.sinh (1 / 4)) < b⁻¹)
    {f : ActualPDE.Surface Γ → ℂ} (hf : MemLp f 2 (ActualPDE.surfaceArea Γ))
    (j : Fin C.count) : ∀ᵐ y ∂(volume : Measure ℝ).restrict (Ici b⁻¹),
      Integrable (fun x => Cusps.pullback C f j x y) Cusps.horocycleMeasure := by
  have hband (n : ℕ) : ∀ᵐ y ∂(volume : Measure ℝ),
      y ∈ Icc b⁻¹ (b⁻¹ + (n : ℝ)) →
        Integrable (fun x => Cusps.pullback C f j x y) Cusps.horocycleMeasure := by
    apply (ae_restrict_iff' measurableSet_Icc).mp
    have h := (actual_annulus_fourier_integral Γ C j b⁻¹ (b⁻¹ + n) hdeep f hf).1.prod_left_ae
    filter_upwards [h, ae_restrict_mem measurableSet_Icc] with y hy hpos
    have hy0 : 0 < y := (lt_trans (by positivity : 0 < 1 / (2 * Real.sinh (1 / 4)))
      hdeep).trans_le hpos.1
    rw [Cusps.horocycleMeasure, ← restrict_Ico_eq_restrict_Icc]
    have hweight : ((1 / y ^ 2 : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast div_ne_zero one_ne_zero (pow_ne_zero 2 hy0.ne')
    convert hy.const_mul ((1 / y ^ 2 : ℝ) : ℂ)⁻¹ using 1
    ext x
    change Cusps.pullback C f j x y = ((1 / y ^ 2 : ℝ) : ℂ)⁻¹ *
      (((1 / y ^ 2 : ℝ) : ℂ) * Cusps.pullback C f j x y)
    rw [← mul_assoc, inv_mul_cancel₀ hweight, one_mul]
  apply (ae_restrict_iff' measurableSet_Ici).mpr
  filter_upwards [ae_all_iff.mpr hband] with y hy hlow
  obtain ⟨n, hn⟩ := exists_nat_ge (y - b⁻¹)
  exact hy n ⟨hlow, by linarith⟩

/-- On the original embedded cusp tails the condition in the paper is
exactly vanishing of the period mean. Integrability adds no hypothesis. -/
theorem hasZeroTailMeans_iff (C : Cusps.CuspAtlas Γ) (b : ℝ)
    (hdeep : 1 / (2 * Real.sinh (1 / 4)) < b⁻¹)
    {f : ActualPDE.Surface Γ → ℂ} (hf : MemLp f 2 (ActualPDE.surfaceArea Γ)) :
    HasZeroTailMeans C b f ↔ ∀ j, ∀ᵐ y ∂(volume : Measure ℝ).restrict (Ici b⁻¹),
      (∫ x, Cusps.pullback C f j x y ∂Cusps.horocycleMeasure) = 0 := by
  constructor
  · intro h j
    exact (h j).mono fun _ hslice => hslice.2
  · intro h j
    exact (tail_slices_integrable C b hdeep hf j).and (h j)

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
/-- An actual representative with all positive-height Fourier means zero
has the required tail means for every positive cutoff circumference. -/
theorem hasZeroTailMeans_of_zeroConstantTerms (C : Cusps.CuspAtlas Γ) {b : ℝ} (hb : 0 < b)
    {f : ActualPDE.Surface Γ → ℂ} (hf : Cusps.HasZeroConstantTerms C f) :
    HasZeroTailMeans C b f := by
  intro j
  have hle : (volume : Measure ℝ).restrict (Ici b⁻¹) ≤ Cusps.heightMeasure :=
    Measure.restrict_mono (fun _ h => (inv_pos.mpr hb).trans_le h) le_rfl
  exact ((hf.1 j).2.and (hf.2 j)).filter_mono (ae_mono hle)

/-- The closed differential form used in Q.8 gives exactly the same finite
energy condition on the same L² class. Only the registered complete-surface
form dictionary is used in this identification. -/
theorem mem_formDomain_iff_closedForm (C : Cusps.CuspAtlas Γ) (b : ℝ)
    (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph Γ))
    (u : ActualPDE.L2Space Γ) :
    u ∈ formDomain C b ↔ WP.V5.DenseSpectral.ActualDualEnergy.energy Γ hG u < ⊤ ∧
      ∃ f : ActualPDE.Surface Γ → ℂ, ∃ hf : MemLp f 2 (ActualPDE.surfaceArea Γ),
        hf.toLp f = u ∧ HasZeroTailMeans C b f := by
  constructor
  · rintro ⟨f, hf, rfl, henergy, hmean⟩
    exact ⟨by simpa only [FermiCollar.ApprovedClassical.actual_form_dictionary Γ hG f hf]
      using henergy, f, hf, rfl, hmean⟩
  · rintro ⟨henergy, f, hf, rfl, hmean⟩
    exact ⟨f, hf, rfl,
      (FermiCollar.ApprovedClassical.actual_form_dictionary Γ hG f hf) ▸ henergy, hmean⟩

end WP.V5.Stage1.DenseCuspZero
