import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualArityBridgeGapGaussian

/-! The Gaussian gap coordinate is independent of the two orthogonal bridge restrictions. -/

noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set WP.Probability.Wiener
open scoped NNReal

namespace WP.V5.Brownian.BC.OrdinaryOffspring

private abbrev ArityTime := Icc (0 : ℝ) 1
private abbrev WienerPath := C(ℝ≥0, ℝ)
private abbrev W : Measure WienerPath := standardWienerPathLaw.toMeasure
private abbrev A := actualBCMarkedProjectionVariance (1, 0)
private def t₁ : ArityTime := ⟨1, zero_le_one, le_rfl⟩
private def X (t : ArityTime) (B : WienerPath) := actualMarkedBridgeCenteredWiener B t

private theorem measurable_eval (t : ArityTime) : Measurable (X t) := by
  have h := (ContinuousMap.measurable_eval t).comp (measurable_actualMarkedBridgeWiener 0)
  change Measurable (fun B : WienerPath => actualMarkedBridgeCenteredWiener B t + (t : ℝ) * 0) at h
  change Measurable (fun B : WienerPath => actualMarkedBridgeCenteredWiener B t)
  simpa only [mul_zero, add_zero] using h

private theorem measurable_gap (b c d : ArityTime) :
    Measurable (actualArityBridgeGapCoordinate b c d) :=
  (((measurable_eval c).sub (measurable_eval b)).div_const _).add
    (((measurable_eval d).sub (measurable_eval t₁)).div_const _)

/-- A deterministic collection of bridge coordinates projected orthogonally against the actual
Gaussian gap direction is jointly independent of that direction. -/
theorem actualArityBridgeGapResidual_indep {ι : Type*} {b c d : ArityTime}
    (τ : ι → ArityTime) (k : ι → ℝ)
    (hk : ∀ j, cov[fun B => actualMarkedBridgeCenteredWiener B (τ j),
      actualArityBridgeGapCoordinate b c d; W] =
        k j * Var[actualArityBridgeGapCoordinate b c d; W]) :
    IndepFun (fun B j => actualMarkedBridgeCenteredWiener B (τ j) -
      k j * actualArityBridgeGapCoordinate b c d B) (actualArityBridgeGapCoordinate b c d) W := by
  classical
  let S := actualArityBridgeGapCoordinate b c d
  let R (j : ι) (B : WienerPath) := X (τ j) B - k j * S B
  have G := actualMarkedBridgeCenteredWiener_isGaussianProcess
  have hS : Measurable S := measurable_gap b c d
  have hLpS : MemLp S 2 W := (actualArityBridgeGapCoordinate_hasGaussianLaw b c d).memLp_two
  have hLpX (t : ArityTime) : MemLp (X t) 2 W := (G.hasGaussianLaw_eval t).memLp_two
  let F : ι ⊕ Unit → WienerPath → ℝ := Sum.elim R fun _ => S
  have hF : IsGaussianProcess F W := by
    apply G.of_isGaussianProcess
    intro j
    let E : Finset ArityTime := {b, c, d, t₁}
    cases j with
    | inl i =>
        let T := insert (τ i) E
        let proj (t : ArityTime) (ht : t ∈ T) : (T → ℝ) →L[ℝ] ℝ :=
          ContinuousLinearMap.proj ⟨t, ht⟩
        let L := (((c : ℝ) - b)⁻¹) • (proj c (by simp [T, E]) - proj b (by simp [T, E])) +
          ((1 - (d : ℝ))⁻¹) • (proj d (by simp [T, E]) - proj t₁ (by simp [T, E]))
        refine ⟨T, proj (τ i) (by simp [T]) - k i • L, ?_⟩
        intro B
        change X (τ i) B - k i * S B =
          X (τ i) B - k i * ((((c : ℝ) - b)⁻¹) * (X c B - X b B) +
            ((1 - (d : ℝ))⁻¹) * (X d B - X t₁ B))
        rw [show S B = (X c B - X b B) / ((c : ℝ) - b) +
          (X d B - X t₁ B) / (1 - (d : ℝ)) from rfl]
        simp only [div_eq_inv_mul]
    | inr i =>
        let proj (t : ArityTime) (ht : t ∈ E) : (E → ℝ) →L[ℝ] ℝ :=
          ContinuousLinearMap.proj ⟨t, ht⟩
        let L := (((c : ℝ) - b)⁻¹) • (proj c (by simp [E]) - proj b (by simp [E])) +
          ((1 - (d : ℝ))⁻¹) • (proj d (by simp [E]) - proj t₁ (by simp [E]))
        refine ⟨E, L, ?_⟩
        intro B
        change S B = (((c : ℝ) - b)⁻¹) * (X c B - X b B) +
          ((1 - (d : ℝ))⁻¹) * (X d B - X t₁ B)
        rw [show S B = (X c B - X b B) / ((c : ℝ) - b) +
          (X d B - X t₁ B) / (1 - (d : ℝ)) from rfl]
        simp only [div_eq_inv_mul]
  have hCov (j : ι) : cov[R j, S; W] = 0 := by
    unfold R
    rw [covariance_fun_sub_left (hLpX (τ j)) (hLpS.const_mul _) hLpS,
      covariance_const_mul_left, covariance_self hS.aemeasurable]
    exact sub_eq_zero.mpr (hk j)
  have hI : IndepFun (fun B j => R j B) (fun B (_ : Unit) => S B) W :=
    IsGaussianProcess.indepFun_of_covariance_eq_zero hF
      (fun i => ((measurable_eval (τ i)).sub (measurable_const.mul hS)).aemeasurable)
      (fun _ => hS.aemeasurable) (fun i _ => hCov i)
  exact hI.comp measurable_id (measurable_pi_apply ())

end WP.V5.Brownian.BC.OrdinaryOffspring
