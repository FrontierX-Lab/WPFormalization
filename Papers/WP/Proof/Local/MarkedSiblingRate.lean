import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryRightSiblingMoment
import Papers.WP.Proof.Local.MarkedSiblingQuadratic

/-! Exponential moments on a shrinking interval around the origin. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
namespace WP.V5.Brownian.BC.OrdinaryOffspring
open private rightSiblingCountReal rightSiblingCountReal_exp_mem_interior
  measurable_rightSiblingCountReal from
  Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryRightSiblingMoment


theorem sibling_exp_quadratic :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ v : ℝ in 𝓝 0,
      (∫⁻ d, ENNReal.ofReal (Real.exp (v * ((d : ℝ) -
        actualOrdinaryRightSiblingMean))) ∂actualOrdinaryRightSiblingStepLaw) ≤
        ENNReal.ofReal (Real.exp (C * v ^ 2)) := by
  obtain ⟨C,hC,hb⟩ := sibling_cgf_quadratic
  refine ⟨C,hC,?_⟩
  let μ := actualOrdinaryRightSiblingStepLaw
  let c := actualOrdinaryRightSiblingMean
  let : IsProbabilityMeasure μ := actualOrdinaryRightSiblingStepLaw_probability
  filter_upwards [hb,
    isOpen_interior.eventually_mem rightSiblingCountReal_exp_mem_interior] with v hv hInt
  have hV : Integrable (fun d => Real.exp (v * rightSiblingCountReal d)) μ :=
    interior_subset (s := integrableExpSet rightSiblingCountReal μ) hInt
  have hL : (∫⁻ d, ENNReal.ofReal (Real.exp (v * rightSiblingCountReal d)) ∂μ) =
      ENNReal.ofReal (mgf rightSiblingCountReal μ v) := by
    have hPos : 0 ≤ᵐ[μ] (fun d => Real.exp (v * rightSiblingCountReal d)) :=
      Eventually.of_forall fun _ => (Real.exp_pos _).le
    have hFin := (lintegral_ofReal_ne_top_iff_integrable hV.aestronglyMeasurable hPos).mpr hV
    rw [mgf,integral_eq_lintegral_of_nonneg_ae hPos hV.aestronglyMeasurable,
      ENNReal.ofReal_toReal hFin]
  have hSplit (d : ℕ) :
      ENNReal.ofReal (Real.exp (v * (rightSiblingCountReal d - c))) =
        ENNReal.ofReal (Real.exp (-(v * c))) *
          ENNReal.ofReal (Real.exp (v * rightSiblingCountReal d)) := by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add]
    congr 2
    ring
  change (∫⁻ d, ENNReal.ofReal (Real.exp (v * (rightSiblingCountReal d - c))) ∂μ) ≤ _
  simp_rw [hSplit]
  have hMeas : Measurable (fun d => ENNReal.ofReal (Real.exp (v * rightSiblingCountReal d))) :=
    (measurable_const.mul measurable_rightSiblingCountReal).exp.ennreal_ofReal
  rw [lintegral_const_mul _ hMeas,hL,← ENNReal.ofReal_mul (Real.exp_pos _).le]
  apply ENNReal.ofReal_le_ofReal
  have hMGF : Real.exp (cgf rightSiblingCountReal μ v) = mgf rightSiblingCountReal μ v :=
    Real.exp_log (mgf_pos hV)
  rw [← hMGF,← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith)

end WP.V5.Brownian.BC.OrdinaryOffspring
