import Papers.WP.Proof.Analysis.Painleve.CCH.ActualCCHData
import Papers.WP.Proof.Analysis.Painleve.ActualNativeSmall
import Papers.WP.Proof.Analysis.BorelLocalCut

/-! The actual principal square-root banks fix the sign of the ordered jump.
Actual canonical native solutions transport each lateral ray separately. -/
noncomputable section
namespace WP.Analysis.PainleveOrderedJumpActual
open Set Filter MeasureTheory Complex Metric
open WP.External.PainleveAnalytic
open WP.Analysis.PainleveBorel WP.Analysis.PainleveCCHActual
open scoped Topology

/-- The actual negative-angle sum minus the actual positive-angle sum. -/
def orderedLaplaceJump (φ x : ℝ) : ℂ :=
  laplaceAlong slitBorelH (-φ) x - laplaceAlong slitBorelH φ x

lemma actual_borel_local_form (z : ℂ) (hz : ‖z - 1‖ < 2 * actualCCHLocalRadius)
    (hi : z.im ≠ 0) :
    slitBorelH z = actualCCHLocalS * (sqrt (1 - z))⁻¹ * actualCCHLocalAlpha z +
      actualCCHLocalBeta z :=
  actualCCHLocal_spec.2.2.2.2.2.2 z
    (by simpa only [mem_ball, dist_eq_norm] using hz) (Or.inl hi)

/-- These are genuine one-sided limits of the same actual Borel function.
The lower bank uses +i sqrt(t-1), the upper bank uses -i sqrt(t-1). -/
theorem actual_borel_bank_limits {t : ℝ} (ht : 1 < t)
    (htr : t ≤ 1 + actualCCHLocalRadius) :
    Tendsto (fun θ : ℝ => slitBorelH (ray θ t)) (𝓝[<] 0)
      (𝓝 (actualCCHLocalS * (I * (Real.sqrt (t - 1) : ℂ))⁻¹ *
        actualCCHLocalAlpha (t : ℂ) + actualCCHLocalBeta (t : ℂ))) ∧
    Tendsto (fun θ : ℝ => slitBorelH (ray θ t)) (𝓝[>] 0)
      (𝓝 (actualCCHLocalS * (-I * (Real.sqrt (t - 1) : ℂ))⁻¹ *
        actualCCHLocalAlpha (t : ℂ) + actualCCHLocalBeta (t : ℂ))) := by
  have htI : t ∈ Ioc 0 (1 + actualCCHLocalRadius) := ⟨by linarith, htr⟩
  have hl := radial_H_lower_bank_limit slitBorelH actualCCHLocalAlpha actualCCHLocalBeta
    actualCCHLocalS actualCCHLocalRadius t actualCCHData.r_pos htI ht.ne'
    actualCCHData.analytic actualCCHData.alpha_analytic actualCCHData.beta_analytic
    actual_borel_local_form
  have hu := radial_H_upper_bank_limit slitBorelH actualCCHLocalAlpha actualCCHLocalBeta
    actualCCHLocalS actualCCHLocalRadius t actualCCHData.r_pos htI ht.ne'
    actualCCHData.analytic actualCCHData.alpha_analytic actualCCHData.beta_analytic
    actual_borel_local_form
  simpa only [ray, mul_comm I, firstCutLowerBank, firstCutUpperBank,
    ite_eq_right (not_lt.mpr ht.le)] using And.intro hl hu

/-- The sign is obtained from the principal lower-minus-upper bank algebra. -/
theorem actual_borel_bank_difference {t : ℝ} (ht : 1 < t) :
    (actualCCHLocalS * (I * (Real.sqrt (t - 1) : ℂ))⁻¹ * actualCCHLocalAlpha (t : ℂ) +
        actualCCHLocalBeta (t : ℂ)) -
      (actualCCHLocalS * (-I * (Real.sqrt (t - 1) : ℂ))⁻¹ *
        actualCCHLocalAlpha (t : ℂ) + actualCCHLocalBeta (t : ℂ)) =
      ((-2 * I) * actualCCHLocalS) * (Real.sqrt (t - 1) : ℂ)⁻¹ *
        actualCCHLocalAlpha (t : ℂ) := by
  have h := firstCutBank_sub slitBorelH actualCCHLocalAlpha actualCCHLocalBeta actualCCHLocalS t
  rw [Set.indicator_of_mem (show t ∈ Ioi (1 : ℝ) from ht)] at h
  simpa only [firstCutLowerBank, firstCutUpperBank, ite_eq_right (not_lt.mpr ht.le)] using h

lemma actual_side_laplace_angle_independent (s : Side) (φ ψ : ℝ)
    (hφ : 0 < φ) (hφπ : φ < Real.pi / 2) (hψ : 0 < ψ) (hψπ : ψ < Real.pi / 2) :
    ∃ R : ℝ, 0 < R ∧ ∀ x : ℝ, R ≤ x →
      laplaceAlong slitBorelH (-sideSign s * φ) x =
        laplaceAlong slitBorelH (-sideSign s * ψ) x := by
  obtain ⟨R, hR, hφray⟩ := actualNativeSolution_original_ray s φ hφ hφπ
  obtain ⟨T, _, hψray⟩ := actualNativeSolution_original_ray s ψ hψ hψπ
  refine ⟨max R T, lt_max_of_lt_left hR, ?_⟩
  intro x hx
  rw [← hφray x ((le_max_left _ _).trans hx), ← hψray x ((le_max_right _ _).trans hx)]

/-- Each fixed allowed angle has the same actual ordered jump on a real tail. -/
theorem orderedLaplaceJump_angle_independent (φ ψ : ℝ)
    (hφ : 0 < φ) (hφπ : φ < Real.pi / 2) (hψ : 0 < ψ) (hψπ : ψ < Real.pi / 2) :
    ∃ R : ℝ, 0 < R ∧ ∀ x : ℝ, R ≤ x → orderedLaplaceJump φ x = orderedLaplaceJump ψ x := by
  obtain ⟨R, hR, hu⟩ := actual_side_laplace_angle_independent .upper φ ψ hφ hφπ hψ hψπ
  obtain ⟨T, _, hl⟩ := actual_side_laplace_angle_independent .lower φ ψ hφ hφπ hψ hψπ
  refine ⟨max R T, lt_max_of_lt_left hR, ?_⟩
  intro x hx
  have hu' := hu x ((le_max_left _ _).trans hx)
  have hl' := hl x ((le_max_right _ _).trans hx)
  simp only [sideSign, neg_one_mul, one_mul, neg_neg] at hu' hl'
  exact congrArg₂ (fun a b : ℂ => a - b) hu' hl'

end WP.Analysis.PainleveOrderedJumpActual
