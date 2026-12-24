import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevReflectedDensityEquation
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualFiveComponentCoefficientReflection
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevReflectedCorrectionCoefficient
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevFiveComponentNonlinearRemainder
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevFiveComponentCoefficientVariation
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevNumericalCoefficientReadout
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualSaddleOriginalAdjacentStokes

/-! Evaluation of the original numerical Stokes multiplier on the physical negative ray. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex Filter Matrix Set PainleveOrderedJumpActual PainleveKapaevActual
open WP.External.PainleveAnalytic
open scoped Topology ComplexConjugate NNReal

private def kapaevOriginalReflectedCoefficient {ρ : ℝ} (a : ℝ)
    (f : KapaevFiveComponentMatrixDensity ρ) (i j : Fin 2) : ℂ :=
  kapaevFiveComponentCauchyCoefficient a ρ (f i j) -
    kapaevFiveComponentCauchyCoefficient a ρ (kapaevFiveComponentReflectedDensity (f i j))

private def kapaevOriginalCoefficientHalfDecay (a : ℝ) : ℝ :=
  Real.exp (-(24 / 5 : ℝ) * saddleScale a)

private def kapaevOriginalCoefficientSpec {ρ : ℝ} (a C K : ℝ)
    (f : KapaevFiveComponentMatrixDensity ρ) : Prop :=
  let X := kapaevOrderedDeformation a
  let L := 4 * (a : ℂ) ^ 3 - actualKapaevH (-1) X
  let D := kapaevOriginalReflectedCoefficient a f
  (kapaevOrderedScalarChange a - kapaevOrderedHamiltonianChange a ^ 2) / 2 = D 0 0 + L * D 1 0 ∧
  ‖D 0 0 - actualSaddleP1 a I 0 0‖ ≤ (K / a) * kapaevOriginalCoefficientHalfDecay a ^ 2 ∧
  ‖D 1 0‖ ≤ (C + K) * Real.sqrt a * kapaevOriginalCoefficientHalfDecay a ^ 2

private theorem exists_eventually_kapaevOriginalCoefficientSpec {ρ : ℝ}
    (hρ : 0 < ρ) (hρ' : ρ ≤ 1) : ∃ C K : ℝ, 0 ≤ C ∧ 0 ≤ K ∧ ∀ᶠ a : ℝ in atTop,
      ∃ f : KapaevFiveComponentMatrixDensity ρ, kapaevOriginalCoefficientSpec a C K f := by
  obtain ⟨C, hC, hLin⟩ := exists_norm_kapaevFiveComponentLinearCoefficient_sub_entries_le
  obtain ⟨K, hK, hNonlin⟩ := eventually_kapaevFiveComponentNonlinearCoefficient_difference_bound hρ I 0
  refine ⟨C, K, hC, hK, ?_⟩
  filter_upwards [hNonlin, eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (1 / ρ),
    eventually_actualKapaevOrdered_regular, eventually_actualKapaevOrdered_entire_frame_reflection,
    eventually_actualKapaevOrdered_hamiltonian_conj]
    with a hN ha hRad hReg hFrame hHam
  let h : KapaevMixedContourScale a ρ := ⟨ha, hρ, hρ', (div_le_iff₀ hρ).mp hRad⟩
  let x := kapaevOrderedDeformation a
  have hx : (-6 * (a : ℂ) ^ 2) ∈ actualKapaevRegularSet 0 := hReg.1
  obtain ⟨hOne, hZero⟩ := original_adjacent_stokes_jumps_eq_one hx
  have hσ : actualPhysicalSaddleMultiplier (-6 * (a : ℂ) ^ 2) = I := by
    obtain ⟨_, _, hU, _⟩ := actualCyclicPhysicalStokesFactors hx hZero
    have h := congrArg (fun T : Mat2 => T 0 1) (hU.symm.trans hOne)
    have h0 : I - actualPhysicalSaddleMultiplier (-6 * (a : ℂ) ^ 2) = 0 := by simpa [upperStokes] using h
    exact (sub_eq_zero.mp h0).symm
  obtain ⟨b, c, hw, hz, hsw, hsz, hErr⟩ := hN h
  let f := actualDividedFiveComponentMatrixDensity h hx hZero
  let g : KapaevFiveComponentMatrixDensity ρ := fun i j => kapaevFiveComponentReflectedDensity (f i j)
  let w := kapaevFiveComponentResidualDensity h I
  let z := kapaevFiveComponentResidualDensity h 0
  let u := kapaevFiveComponentMatrixBoundary h false f
  let v := kapaevFiveComponentMatrixBoundary h false g
  let D := kapaevOriginalReflectedCoefficient a f
  let Cauchy := kapaevFiveComponentCauchyCoefficient a ρ
  have hFσ (s : ℂ) (hs : actualPhysicalSaddleMultiplier (-6 * (a : ℂ) ^ 2) = s)
      (hb : ∀ i j, KapaevFiveComponentJumpBound (kapaevFiveComponentResidualDensity h s i j) b) :
      f = kapaevFiveComponentResidualDensity h s +
        mulKapaevFiveComponentJump u (kapaevFiveComponentResidualDensity h s) hb := by
    subst s
    exact actualDividedFiveComponent_densityEquation h hx hZero hb
  have hf : f = w + mulKapaevFiveComponentJump u w hw := hFσ I hσ hw
  have hg : g = z + mulKapaevFiveComponentJump v z hz :=
    kapaevFiveComponentReflected_densityEquation h f hw hz hf
  have hE := hErr u v (congrArg (kapaevFiveComponentMatrixBoundary h false) hf)
    (congrArg (kapaevFiveComponentMatrixBoundary h false) hg)
  have hCauchy (i j : Fin 2) :
      D i j = (Cauchy (w i j) - Cauchy (z i j)) +
        (Cauchy (mulKapaevFiveComponentJump u w hw i j) -
          Cauchy (mulKapaevFiveComponentJump v z hz i j)) := by
    change Cauchy (f i j) - Cauchy (g i j) = _
    conv_lhs =>
      rw [hf, hg]
    simp only [Pi.add_apply, Cauchy, kapaevFiveComponentCauchyCoefficient_add h]
    ring
  have hExact : EqOn (actualKapaevDeformedCorrection a ρ x)
      (kapaevFiveComponentCorrectionMatrix a ρ f) (actualDividedOffSupport a ρ) := by
    intro lam hlam
    ext i j
    exact eq_actualDividedCorrection_identity_add_density h hx hZero i j hlam
  have hRatio := actualOrderedCoefficient_eq_reflected_correction h f hReg (by exact hZero)
    (fun lam => (hFrame lam).1) hHam hExact
  have hRef (i j : Fin 2) :
      D i j = (kapaevFiveComponentCorrectionCoefficient a ρ f -
        (kapaevFiveComponentCorrectionCoefficient a ρ f).map conj) i j := by
    change Cauchy (f i j) - Cauchy (g i j) = _
    rw [show Cauchy (g i j) = conj (Cauchy (f i j)) from
      kapaevFiveComponentCauchyCoefficient_reflect h (f i j)]
    rfl
  refine ⟨f, ?_, ?_, ?_⟩
  · change (kapaevOrderedScalarChange a - kapaevOrderedHamiltonianChange a ^ 2) / 2 =
      D 0 0 + (4 * (a : ℂ) ^ 3 - actualKapaevH (-1) x) * D 1 0
    rw [hRef,hRef]
    exact hRatio
  · change ‖D 0 0 - actualSaddleP1 a I 0 0‖ ≤ _
    rw [hCauchy, show Cauchy (w 0 0) - Cauchy (z 0 0) = actualSaddleP1 a I 0 0 by
      simpa only [Cauchy, w, z, sub_zero] using
        kapaevFiveComponentResidualDensity_diagonal_coefficient_sub h I 0, add_sub_cancel_left]
    exact hE 0 0
  · change ‖D 1 0‖ ≤ _
    rw [hCauchy]
    refine (norm_add_le _ _).trans ?_
    have hLin₁ := hLin h I 0 1 0
    have hlo : ‖Cauchy (w 1 0) - Cauchy (z 1 0)‖ ≤
        C * Real.sqrt a * kapaevOriginalCoefficientHalfDecay a ^ 2 := by
      change ‖Cauchy (w 1 0) - Cauchy (z 1 0)‖ ≤
        C * ‖I - (0 : ℂ)‖ * Real.sqrt a * kapaevOriginalCoefficientHalfDecay a ^ 2 at hLin₁
      rw [sub_zero, Complex.norm_I, mul_one] at hLin₁
      exact hLin₁
    have hs : 1 ≤ Real.sqrt a := (Real.le_sqrt (by norm_num) h.positiveScale.le).2 (by linarith)
    have hKβ : K / a ≤ K * Real.sqrt a :=
      (div_le_self hK ha).trans (le_mul_of_one_le_right hK hs)
    have hE₁ := (hE 1 0).trans (mul_le_mul_of_nonneg_right hKβ (sq_nonneg _))
    have hh := add_le_add hlo hE₁
    change _ ≤ (C + K) * Real.sqrt a * kapaevOriginalCoefficientHalfDecay a ^ 2
    refine hh.trans_eq ?_
    change C * Real.sqrt a * kapaevOriginalCoefficientHalfDecay a ^ 2 +
      K * Real.sqrt a * kapaevOriginalCoefficientHalfDecay a ^ 2 = _
    ring

/-- The original physical ratio gives exactly the required numerical Stokes multiplier. -/
theorem actual_original_numerical_stokes : piStokesMultiplier = -S₁ := by
  classical
  let ρ : ℝ := 1 / 2
  obtain ⟨C, K, hC, hK, hEventually⟩ :=
    exists_eventually_kapaevOriginalCoefficientSpec (ρ := ρ) (by norm_num [ρ]) (by norm_num [ρ])
  let F (a : ℝ) : KapaevFiveComponentMatrixDensity ρ :=
    if h : ∃ f, kapaevOriginalCoefficientSpec a C K f then Classical.choose h else 0
  have hF : ∀ᶠ a : ℝ in atTop, kapaevOriginalCoefficientSpec a C K (F a) := by
    filter_upwards [hEventually] with a ha
    simpa only [F, dite_eq_left ha] using Classical.choose_spec ha
  let D (a : ℝ) := kapaevOriginalReflectedCoefficient a (F a)
  let c (a : ℝ) := 4 * (a : ℂ) ^ 3 - actualKapaevH (-1) (kapaevOrderedDeformation a)
  have hError : Tendsto (fun a => kapaevOrderedSaddleWeight a * (D a 0 0 - actualSaddleP1 a I 0 0))
      atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hDecay : Tendsto (fun a : ℝ => K * Real.rpow a (-(3 / 4) : ℝ)) atTop (𝓝 0) := by
      simpa only [Real.rpow_eq_pow, mul_zero] using
        (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 4)).const_mul K
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hDecay
    filter_upwards [hF, eventually_gt_atTop (0 : ℝ)] with a hBound ha
    exact norm_weighted_saddleRemainder_le ha _ hBound.2.1
  obtain ⟨B, hB, hH⟩ := exists_actualKapaevOrdered_H_bare_bound
  have hc : ∀ᶠ a : ℝ in atTop, ‖c a‖ ≤ B / a ^ 2 := by
    filter_upwards [hH] with a ha
    exact (norm_sub_rev _ _).trans_le ha.2
  have hOff : Tendsto (fun a => kapaevOrderedSaddleWeight a * (c a * D a 1 0)) atTop (𝓝 0) :=
    tendsto_scaled_kapaevFiveComponentCoefficient_mul_of_quadratic_bound c (fun a => D a 1 0)
      hB.le (add_nonneg hC hK) hc (hF.mono fun _ ha => ha.2.2)
  apply actual_numerical_stokes_of_orderedGaussian
  have h := ((actualSaddleP1_leading I).add hError).add hOff
  rw [add_zero, add_zero] at h
  apply h.congr'
  filter_upwards [hF] with a ha
  change kapaevOrderedSaddleWeight a * actualSaddleP1 a I 0 0 +
    kapaevOrderedSaddleWeight a * (D a 0 0 - actualSaddleP1 a I 0 0) +
    kapaevOrderedSaddleWeight a * (c a * D a 1 0) = _
  rw [ha.1]
  ring

end WP.Analysis.PainleveKapaevSaddleActual
