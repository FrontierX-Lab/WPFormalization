import Papers.WP.Proof.Spectral.PattersonSullivan.UniversalQuarterUpper
import Papers.WP.Proof.Spectral.Classical.PositiveActualGround

/-! The modulus is contractive in the exact original extended closed
form, by actual compact smooth approximation. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
open Filter Set MeasureTheory InnerProductSpace
open scoped UpperHalfPlane MatrixGroups Topology ENNReal

namespace WP.V5.Spectral.PattersonSullivan
open WP.Analysis
open WP.Geometry.HyperbolicModel
open WP.V5.Task2.CriticalMoving PartialSpectral
open WP.V5.Spectral.OperatorFormCore
open WP.V5.Spectral.OriginalWeakForm
open WP.V5.Spectral.PositiveGround
open WP.V5.DenseSpectral.ActualDualEnergy

variable (G : Subgroup SL(2,ℝ)) [DiscreteTopology G] [IsCancelSMul G ℍ]

def actualLpModulus (u : ActualOperator.H G) : ActualOperator.H G :=
  (memLp_modulus (Lp.memLp u)).toLp (modulusValue ∘ (u : OrbitSurface G → ℂ))

theorem actualLpModulus_ae (u : ActualOperator.H G) :
    (actualLpModulus G u : OrbitSurface G → ℂ) =ᵐ[OrbitSurface.area G]
      modulusValue ∘ (u : OrbitSurface G → ℂ) :=
  (memLp_modulus (Lp.memLp u)).coeFn_toLp

theorem norm_actualLpModulus (u : ActualOperator.H G) : ‖actualLpModulus G u‖ = ‖u‖ := by
  simpa only [actualLpModulus,Lp.toLp_coeFn] using norm_modulus_toLp (Lp.memLp u)

theorem actual_dualEnergy_modulus_le
    (hG : GraphSingleValued (ActualOperator.closedDifferentialGraph G))
    (u : ActualOperator.H G) (hu : energy G hG u < ⊤) :
    energy G hG (actualLpModulus G u) ≤ energy G hG u := by
  let A := ActualOperator.laplacian G hG
  let m := actualLpModulus G u
  obtain ⟨F,hF,hFc,hFL,_hTail,hFE⟩ := actual_smooth_compact_approximation_of_formCoreTarget
    OperatorFormCore.Classical.nonnegative_selfAdjoint_form_core G hG u hu
  have hApprox (n : ℕ) : ∃ ε > 0, ∃ hM : ActualPDE.IsSmoothSquareIntegrable G
      (complexSmoothModulus ε ∘ F n),
      dist (hM.2.toLp _) ((memLp_modulus (hF n).2).toLp _) < 1/((n:ℝ)+1) := by
    obtain ⟨ε,hε,_hLp,hD⟩ := exists_smooth_modulus_toLp_dist_lt (hF n).2 (hFc n)
      (by positivity : 0 < 1/((n:ℝ)+1))
    exact ⟨ε,hε,actual_smoothModulus_smooth G hε (F n) (hF n),hD⟩
  choose ε hε hM hApp using hApprox
  let x (n : ℕ) := (hF n).2.toLp (F n)
  let y (n : ℕ) := (hM n).2.toLp (complexSmoothModulus (ε n) ∘ F n)
  let z (n : ℕ) := (memLp_modulus (hF n).2).toLp (modulusValue ∘ F n)
  have hZ : Tendsto z atTop (𝓝 m) := by
    rw [tendsto_iff_dist_tendsto_zero] at hFL ⊢
    exact squeeze_zero (fun _ => dist_nonneg) (fun n => by
      simpa only [m,actualLpModulus,z,Lp.toLp_coeFn] using modulus_toLp_dist_le (hF n).2 (Lp.memLp u)) hFL
  have hY : Tendsto y atTop (𝓝 m) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    have hR : Tendsto (fun n : ℕ => 1/((n:ℝ)+1)) atTop (𝓝 0) := by
      simp only [one_div]
      exact tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    have hL := hR.add (tendsto_iff_dist_tendsto_zero.mp hZ)
    rw [zero_add] at hL
    exact squeeze_zero (fun _ => dist_nonneg) (fun n =>
      (dist_triangle (y n) (z n) m).trans (add_le_add (hApp n).le le_rfl)) hL
  have hYE (n : ℕ) : energy G hG (y n) ≤ energy G hG (x n) := by
    change energy G hG ((hM n).2.toLp _) ≤ energy G hG ((hF n).2.toLp _)
    rw [actualFormDictionary G hG,actualFormDictionary G hG]
    exact actual_smoothModulus_weakEnergy_le G (hε n) (F n) (hF n)
  apply iSup_le
  intro w
  change ENNReal.ofReal (formScore A m w) ≤ energy G hG u
  have hC : Continuous (fun v : ActualOperator.H G => formScore A v w) := by
    unfold formScore
    fun_prop
  apply le_of_tendsto_of_tendsto
    (ENNReal.tendsto_ofReal (hC.continuousAt.tendsto.comp hY)) hFE
  exact .of_forall fun n => (le_iSup
    (fun w : A.domain => ENNReal.ofReal (formScore A (y n) w)) w).trans (hYE n)

#print axioms actual_dualEnergy_modulus_le

end WP.V5.Spectral.PattersonSullivan
