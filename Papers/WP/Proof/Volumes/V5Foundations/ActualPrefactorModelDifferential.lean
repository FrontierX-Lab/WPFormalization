import Papers.WP.Proof.Analysis.V5Foundations.ActualKernelMomentDifferentials
import Papers.WP.Proof.Marked.ModelDifferential
import Papers.WP.Proof.Analysis.ExtractionFactorization
/-! Exact PF11 primitive and literal marked-model derivative on the full
half-open parameter interval, using actual two-sided analytic neighborhoods. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.FoundationsPrefactorProof
open Set Filter
open scoped Topology
open WP.V5.FoundationsDifferentialProof
lemma markedModel_log_decomposition_of_pos (g p : ℕ) (hs : Stable g p)
    (Y : ℝ) (hr : 0 < r Y) (ha : 0 < a Y) (hA : 0 < A Y) (ht : 0 < Theta Y) :
    Real.log (markedModel g p Y) =
      Real.log (Real.Gamma (complexity g p)*(4:ℝ)⁻¹^g/Real.sqrt (Real.pi*complexity g p))-
      (complexity g p:ℝ)*Real.log (Z Y)+
      ((1/2:ℝ)*Real.log (A Y*Theta Y)+((p:ℝ)/2)*Real.log (r Y)) := by
  have hh : 0 < (complexity g p:ℝ) := by
    exact_mod_cast (show 0 < complexity g p by unfold Stable at hs;unfold complexity;omega)
  have hC : 0 < Real.Gamma (complexity g p)*(4:ℝ)⁻¹^g/Real.sqrt (Real.pi*complexity g p) := by
    exact div_pos (mul_pos (Real.Gamma_pos_of_pos hh) (pow_pos (by norm_num) _))
      (Real.sqrt_pos.mpr (mul_pos Real.pi_pos hh))
  have hZ : 0 < Z Y := by
    unfold Z
    exact mul_pos (mul_pos hA ha) (Real.rpow_pos_of_pos hr _)
  have hP : 0 < Real.rpow (r Y) ((p:ℝ)/2) := Real.rpow_pos_of_pos hr _
  have hS : 0 < Real.sqrt (A Y*Theta Y) := Real.sqrt_pos.mpr (mul_pos hA ht)
  rw [markedModel,Real.log_mul (mul_ne_zero (mul_ne_zero hC.ne' (pow_ne_zero _ (inv_ne_zero hZ.ne'))) hP.ne') hS.ne',
    Real.log_mul (mul_ne_zero hC.ne' (pow_ne_zero _ (inv_ne_zero hZ.ne'))) hP.ne',
    Real.log_mul hC.ne' (pow_ne_zero _ (inv_ne_zero hZ.ne')),Real.log_pow,Real.log_inv,
    Real.rpow_eq_pow,Real.log_rpow hr,Real.log_sqrt (mul_pos hA ht).le]
  ring

lemma logATheta_hasDerivAt_physical (Y : ℝ) (hY : Y ∈ Ico 0 y₀) :
    HasDerivAt (fun x => Real.log (A x*Theta x))
      ((((3/2:ℝ)*Theta Y+3-1/A Y)/r Y-deriv a Y/a Y)+
        (deriv a Y/a Y+(2*Theta Y+1-2*moment₁ Y)/r Y)) Y := by
  have hD := Analysis.stationaryParameterDomain_contains Y hY
  have hAc := (A_real_analytic_on_stationary_domain Y hD).continuousAt
  have hTc := (Theta_real_analytic_physical Y hY).continuousAt
  have hA := Analysis.marked_A_pos Y ⟨hY.1,hY.2.le⟩
  have hT := Analysis.marked_Theta_pos Y ⟨hY.1,hY.2.le⟩
  apply ((logA_hasDerivAt_physical Y hY).add (logTheta_hasDerivAt_physical Y hY)).congr_of_eventuallyEq
  filter_upwards [hAc.tendsto.eventually (eventually_gt_nhds hA),
    hTc.tendsto.eventually (eventually_gt_nhds hT)] with x hx ht
  exact Real.log_mul hx.ne' ht.ne'

lemma primitive_hasDerivAt_physical (p : ℕ) (Y : ℝ) (hY : Y ∈ Ico 0 y₀) :
    HasDerivAt (fun x => (1/2:ℝ)*Real.log (A x*Theta x)+((p:ℝ)/2)*Real.log (r x))
      (transportBeta p Y/(A Y*r Y)) Y := by
  have hd := ((logATheta_hasDerivAt_physical Y hY).const_mul (1/2:ℝ)).add
    (((r_hasDerivAt_physical Y hY).log (r_pos Y hY).ne').const_mul ((p:ℝ)/2))
  convert hd using 1
  unfold transportBeta
  field_simp [(Analysis.marked_A_pos Y ⟨hY.1,hY.2.le⟩).ne',(r_pos Y hY).ne']
  ring

lemma prefactor_primitive_identity (p : ℕ) (Y : ℝ) (hY : Y ∈ Ico 0 y₀) :
    transportBeta p Y/(A Y*r Y) =
      (1/2:ℝ)*deriv (fun t => Real.log (A t*Theta t)) Y +
        (p:ℝ)/2*deriv (fun t => Real.log (r t)) Y := by
  rw [(logATheta_hasDerivAt_physical Y hY).deriv,
    ((r_hasDerivAt_physical Y hY).log (r_pos Y hY).ne').deriv]
  unfold transportBeta
  field_simp [(Analysis.marked_A_pos Y ⟨hY.1,hY.2.le⟩).ne',(r_pos Y hY).ne']
  ring

lemma markedModel_log_hasDerivAt_physical (g p : ℕ) (hs : Stable g p)
    (Y : ℝ) (hY : Y ∈ Ico 0 y₀) :
    HasDerivAt (fun x => Real.log (markedModel g p x))
      (((complexity g p:ℝ)+transportBeta p Y)/(A Y*r Y)) Y := by
  have hd := ((hasDerivAt_const Y
      (Real.log (Real.Gamma (complexity g p)*(4:ℝ)⁻¹^g/Real.sqrt (Real.pi*complexity g p)))).sub
      ((logZ_hasDerivAt_physical Y hY).const_mul (complexity g p:ℝ))).add
        (primitive_hasDerivAt_physical p Y hY)
  have hD := Analysis.stationaryParameterDomain_contains Y hY
  have hAc := (A_real_analytic_on_stationary_domain Y hD).continuousAt
  have hTc := (Theta_real_analytic_physical Y hY).continuousAt
  have hrc := (Analysis.V5.first_root_real_analytic_on_open_domain Y hD).continuousAt
  have hac := (a_real_analytic Y).continuousAt
  have he : (fun x => Real.log (markedModel g p x)) =ᶠ[𝓝 Y]
      (fun x => Real.log (Real.Gamma (complexity g p)*(4:ℝ)⁻¹^g/Real.sqrt (Real.pi*complexity g p))-
        (complexity g p:ℝ)*Real.log (Z x)+
        ((1/2:ℝ)*Real.log (A x*Theta x)+((p:ℝ)/2)*Real.log (r x))) := by
    filter_upwards [hAc.tendsto.eventually (eventually_gt_nhds (Analysis.marked_A_pos Y ⟨hY.1,hY.2.le⟩)),
      hTc.tendsto.eventually (eventually_gt_nhds (Analysis.marked_Theta_pos Y ⟨hY.1,hY.2.le⟩)),
      hrc.tendsto.eventually (eventually_gt_nhds (r_pos Y hY)),
      hac.tendsto.eventually (eventually_gt_nhds (a_pos Y hY))] with x hx ht hr ha
    exact markedModel_log_decomposition_of_pos g p hs x hr ha hx ht
  convert hd.congr_of_eventuallyEq he using 1
  ring

lemma markedModel_continuousAt_physical (g p : ℕ) (Y : ℝ) (hY : Y ∈ Ico 0 y₀) :
    ContinuousAt (markedModel g p) Y := by
  have hD := Analysis.stationaryParameterDomain_contains Y hY
  have hA := (A_real_analytic_on_stationary_domain Y hD).continuousAt
  have hT := (Theta_real_analytic_physical Y hY).continuousAt
  have hr := (Analysis.V5.first_root_real_analytic_on_open_domain Y hD).continuousAt
  have ha := (a_real_analytic Y).continuousAt
  have hZ : ContinuousAt Z Y := by
    exact ((hA.mul ha).mul (hr.rpow_const (Or.inl (r_pos Y hY).ne')))
  unfold markedModel
  exact (((continuousAt_const.mul ((hZ.inv₀ (Analysis.marked_Z_pos Y hY).ne').pow _)).mul
    (hr.rpow_const (Or.inl (r_pos Y hY).ne'))).mul (hA.mul hT).sqrt)

end WP.V5.FoundationsPrefactorProof
