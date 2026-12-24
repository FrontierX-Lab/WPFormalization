import Papers.WP.Proof.Spectral.RawLowSpace.Rayleigh

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Spectral.RawLowSpace
open WP.V5.Task2.CriticalMoving WP.V5.Stage1.CriticalMatching
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal BigOperators
variable (Γ:Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
variable (hG:PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph Γ))
variable [IsFiniteMeasure (ActualPDE.surfaceArea Γ)]

omit [IsFiniteMeasure (ActualPDE.surfaceArea Γ)] in
/-- Original raw physical mass equals the norm of its SAME actual L2
class. No total-area normalization or discarded zero class is inserted. -/
lemma original_toLp_square_mass (f:ActualPDE.Surface Γ→ℂ)
    (hf:MemLp f 2 (ActualPDE.surfaceArea Γ)) :
    ENNReal.ofReal (‖hf.toLp f‖^2)=∫⁻q,ENNReal.ofReal (‖f q‖^2) ∂ActualPDE.surfaceArea Γ := by
  have hi:Integrable (fun q=>‖f q‖^2) (ActualPDE.surfaceArea Γ):=
    (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  have he:‖hf.toLp f‖^2=∫q,‖f q‖^2 ∂ActualPDE.surfaceArea Γ := by
    calc
      _ = (inner ℂ (hf.toLp f) (hf.toLp f)).re := (inner_self_eq_norm_sq (𝕜:=ℂ) _).symm
      _ = ∫q,(inner ℂ ((hf.toLp f) q) ((hf.toLp f) q)).re ∂ActualPDE.surfaceArea Γ :=
        (integral_re (L2.integrable_inner (𝕜:=ℂ) (hf.toLp f) (hf.toLp f))).symm
      _ = ∫q,‖f q‖^2 ∂ActualPDE.surfaceArea Γ := by
        apply integral_congr_ae
        filter_upwards [hf.coeFn_toLp] with q hq
        rw [hq]
        exact inner_self_eq_norm_sq (𝕜:=ℂ) (f q)
  rw [he]
  exact ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall (fun _=>sq_nonneg _))

/-- The actual raw COMPLETE low space supplies exactly the original
hLow premise consumed by the frozen weak-H1 modified-geometry proof. -/
theorem rawWindow_original_mass_rayleigh (t:ℝ) (ht:0 ≤ t) (f:rawWindow Γ hG t) :
    WP.V5.DenseSpectral.ActualDualEnergy.energy Γ hG ((rawWindow_smooth Γ hG t f).2.toLp f.val)≤
      ENNReal.ofReal t*(∫⁻q,ENNReal.ofReal (‖f.val q‖^2) ∂ActualPDE.surfaceArea Γ) := by
  rw [←original_toLp_square_mass Γ f.val (rawWindow_smooth Γ hG t f).2]
  exact rawWindow_rayleigh Γ hG t ht f

/-- The integer original closed-prefix count is EXACTLY raw dimension
minus ONE. Finite dimensionality and full multiplicity are internal. -/
theorem rawWindow_dimension_minus_one_eq_original_count (t:ℝ) :
    ((Module.finrank ℂ (rawWindow Γ hG t)-1:ℕ):ℝ≥0∞)=
      ActualOperator.lowEnergyMeasure Γ hG {e|e.val ≤ t} := by
  rw [rawWindow_finrank,Nat.add_sub_cancel,actualLowMeasure_window_eq_finrank Γ hG t]
end WP.V5.Spectral.RawLowSpace
