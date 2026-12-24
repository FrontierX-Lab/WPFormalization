import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualConeEndColumnDecay
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualDividedSaddleRecessiveFormula

/-! The actual saddle tails lie in the angular decay regions of the same
original Lax solution. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex Filter Set Matrix PainleveKapaevActual PainleveInfinityActual
open PainleveSpectralActual PainleveSpectralConeActual PainleveVerticalActual PainleveLowerActual
open scoped Topology Matrix.Norms.Elementwise

private theorem rotateActualEntireFrame_zero (F : ℂ → Mat2) (z : ℂ) :
    rotateActualEntireFrame 0 F z = F z := by
  have hJ : kapaevEigenvectorRotation 0 = 1 := by
    rcases kapaevEigenvectorRotation_cases 0 with h|h
    · exact h.2
    · rw [kapaevPhaseSign_eq,zpow_zero] at h
      norm_num at h
  have hD : kapaevRotationFrame 0 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [kapaevRotationFrame,kapaevRotation,Matrix.one_apply]
  simp [rotateActualEntireFrame,kapaevQuarterRotation,kapaevSpectralAngle,kapaevRotation,hJ,hD]

private theorem actualCyclicUpperFrame_zero (x z : ℂ) :
    actualCyclicUpperFrame 0 x z = actualEntireMatrix 0 x z := by
  simp [actualCyclicUpperFrame,kapaevRotation,rotateActualEntireFrame_zero]

private theorem actualCyclicUpperFrame_zero_eq_lower {x : ℂ}
    (hZero : actualCyclicStokesJump 0 x = 1) (z : ℂ) :
    actualCyclicUpperFrame 0 x z = actualLowerEntireMatrix 0 x z := by
  rw [actualCyclicUpperFrame_eq_lower_mul_jump,hZero,mul_one]
  simp [actualCyclicLowerFrame,kapaevRotation,rotateActualEntireFrame_zero]

private theorem angularBalance_contract_saddleUpperEntry {t : ℝ} (ht : 1 ≤ t) (F : Mat2) :
    ‖F * saddleUpperEntry‖ ≤ 4 * ‖angularBalance t * F * firstSpectralColumn‖ := by
  let E := saddleUpperEntry
  let J := firstSpectralColumn
  have hJE : J * E = E := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [J,E,firstSpectralColumn,saddleUpperEntry,Matrix.mul_apply,Fin.sum_univ_two]
  have hE : ‖E‖ ≤ 1 := by
    apply (Matrix.norm_le_iff zero_le_one).mpr
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [E,saddleUpperEntry]
  have hF := norm_unbalanced_spectral_projection ht F J
  calc
    _ = ‖F * J * E‖ := by rw [mul_assoc,hJE]
    _ ≤ 2 * ‖F * J‖ * ‖E‖ := mat2_norm_mul_le _ _
    _ ≤ 2 * (2 * ‖angularBalance t * F * J‖) * 1 := by gcongr
    _ = _ := by ring

private theorem tendsto_saddle_norm_atTop {a : ℝ} (ha : 0 < a) :
    Tendsto (fun q => ‖saddleContour a q‖) atTop atTop := by
  have h : Tendsto (fun q : ℝ => 6*a*q) atTop atTop := by
    simpa only [id_eq,mul_comm] using tendsto_id.atTop_mul_const (show 0 < 6*a by positivity)
  apply tendsto_atTop_mono' atTop _ h
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with q hq
  simpa only [abs_of_nonneg hq] using saddleContour_norm_lower ha q

private theorem tendsto_saddle_norm_atBot {a : ℝ} (ha : 0 < a) :
    Tendsto (fun q => ‖saddleContour a q‖) atBot atTop := by
  have h := (tendsto_saddle_norm_atTop ha).comp tendsto_neg_atBot_atTop
  simpa only [Function.comp_def,saddleContour_conj,Complex.norm_conj] using h

private theorem physical_saddle_recessive_column_end {a : ℝ} (ha : 0 < a)
    {x : ℂ} (hx : x ∈ actualKapaevRegularSet 0) (hZero : actualCyclicStokesJump 0 x = 1)
    (Λ : Filter ℝ) (direction : ℝ) (hD : |direction| = 1)
    (hNorm : Tendsto (fun q => ‖saddleContour a q‖) Λ atTop)
    (hArg : Tendsto (fun q => (saddleContour a q).arg) Λ (𝓝 (direction * (2*Real.pi/5)))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ q in Λ,
      ‖actualCyclicUpperFrame 0 x (saddleContour a q) * saddleUpperEntry‖ ≤
        C * ‖saddleContour a q‖ *
          Real.exp (-(Real.sqrt ‖saddleContour a q‖)^5 / 4) := by
  obtain ⟨ε,C,hε,hC,hDecay⟩ := actual_first_column_decay_near_cone_end 0 hx direction hD
  refine ⟨4*C,by positivity,?_⟩
  have hT := Real.tendsto_sqrt_atTop.comp hNorm
  have hNear := hArg.eventually (Metric.ball_mem_nhds _ hε)
  filter_upwards [hT.eventually hDecay,hT.eventually (eventually_ge_atTop (1 : ℝ)),hNear] with q hQ hq hφ
  let z := saddleContour a q
  let t := Real.sqrt ‖z‖
  have ht : 1 ≤ t := hq
  have htZ : t^2 = ‖z‖ := Real.sq_sqrt (norm_nonneg z)
  have hz : spectralConeRay (t^2) z.arg = z := by
    rw [spectralConeRay,htZ,mul_comm I,Complex.norm_mul_exp_arg_mul_I]
  have hDq := hQ z.arg (by simpa only [Metric.mem_ball,Real.dist_eq] using hφ)
  change ‖angularBalance t * (if direction = 1 then actualEntireMatrix 0 x else
    actualLowerEntireMatrix 0 x) (spectralConeRay (t^2) z.arg) * firstSpectralColumn‖ ≤ _ at hDq
  rw [hz] at hDq
  have hF : (if direction = 1 then actualEntireMatrix 0 x else actualLowerEntireMatrix 0 x) z =
      actualCyclicUpperFrame 0 x z := by
    split_ifs
    · exact (actualCyclicUpperFrame_zero x z).symm
    · exact (actualCyclicUpperFrame_zero_eq_lower hZero z).symm
  rw [hF] at hDq
  change ‖angularBalance t * actualCyclicUpperFrame 0 x z * firstSpectralColumn‖ ≤
    C*t^2*Real.exp (-(t^5)/4) at hDq
  calc
    _ ≤ 4 * ‖angularBalance t * actualCyclicUpperFrame 0 x z * firstSpectralColumn‖ :=
      angularBalance_contract_saddleUpperEntry ht _
    _ ≤ 4 * (C * t^2 * Real.exp (-(t^5)/4)) := by gcongr
    _ = _ := by change _ = 4 * C * ‖z‖ * Real.exp (-(t^5)/4); rw [← htZ]; ring

/-- The actual first Lax column retains its exponential decay at both ends of
the original saddle, after the temporary angular balancing is removed. -/
theorem physical_saddle_recessive_column_exponential_bound {a : ℝ} (ha : 0 < a)
    {x : ℂ} (hx : x ∈ actualKapaevRegularSet 0) (hZero : actualCyclicStokesJump 0 x = 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ q in cocompact ℝ,
      ‖actualCyclicUpperFrame 0 x (saddleContour a q) * saddleUpperEntry‖ ≤
        C * ‖saddleContour a q‖ *
          Real.exp (-(Real.sqrt ‖saddleContour a q‖)^5 / 4) := by
  have hArgNeg : Tendsto (fun q => (saddleContour a q).arg) atTop (𝓝 ((-1 : ℝ)*(2*Real.pi/5))) := by
    convert saddleContour_arg_atTop ha using 2 <;> ring
  obtain ⟨C₁,hC₁,hAtTop⟩ := physical_saddle_recessive_column_end ha hx hZero atTop (-1)
    (by norm_num) (tendsto_saddle_norm_atTop ha) hArgNeg
  obtain ⟨C₂,hC₂,hAtBot⟩ := physical_saddle_recessive_column_end ha hx hZero atBot 1
    (by norm_num) (tendsto_saddle_norm_atBot ha) (by simpa only [one_mul] using saddleContour_arg_atBot ha)
  refine ⟨max C₁ C₂,hC₁.trans (le_max_left _ _),?_⟩
  rw [cocompact_eq_atBot_atTop, eventually_sup]
  constructor
  · filter_upwards [hAtBot] with q hq
    exact hq.trans (by gcongr; exact le_max_right _ _)
  · filter_upwards [hAtTop] with q hq
    exact hq.trans (by gcongr; exact le_max_left _ _)

/-- The earlier polynomial support bound follows from the stronger exponential bound. -/
theorem physical_saddle_recessive_column_bound {a : ℝ} (ha : 0 < a)
    {x : ℂ} (hx : x ∈ actualKapaevRegularSet 0) (hZero : actualCyclicStokesJump 0 x = 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ q in cocompact ℝ,
      ‖actualCyclicUpperFrame 0 x (saddleContour a q) * saddleUpperEntry‖ ≤
        C * ‖saddleContour a q‖ := by
  obtain ⟨C, hC, hB⟩ := physical_saddle_recessive_column_exponential_bound ha hx hZero
  refine ⟨C, hC, hB.mono fun q hq => hq.trans ?_⟩
  exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by norm_num)))

#print axioms physical_saddle_recessive_column_bound

end WP.Analysis.PainleveKapaevSaddleActual
