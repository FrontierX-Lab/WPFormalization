import Papers.WP.Proof.Spectral.Huang.IntegratedCarrierCutoff

/-! Integrated vanishing above the Euler cutoff for nonnegative test functions. -/
noncomputable section
universe u v w
namespace WP.V5.Spectral.RecordsProof
open WP WP.External Finset MeasureTheory

variable {P : PsiTheory} (G : WeilPeterssonGeometry.{u, v} P)
  (H : HyperbolicCurveGeometry.{u, v, w} G) (A : HuangCarrierGeometry G H)
  {f : ℝ → ℝ} {T B : ℝ} {g n : ℕ}

theorem integrated_pattern_nonneg (g n h a k : ℕ) (hs : Stable h (a + k))
    (hnn : ∀ x, 0 ≤ f x) (T : ℝ) (p : CarrierPattern k) :
    0 ≤ ∫ y in {y : p.Edge → ℝ | ∀ e, 0 < y e},
      huangCarrierFibre G A.bordered h a k hs (p.slotLengths y) f T *
        actualCarrierKernel G p g n h a (p.slotLengths y) := by
  classical
  apply integral_nonneg
  intro y
  dsimp only [Pi.zero_apply]
  unfold huangCarrierFibre
  split_ifs with hx
  · apply mul_nonneg
    · apply div_nonneg _ (by unfold wpVolume; positivity)
      apply integral_nonneg
      intro X
      dsimp only [Pi.zero_apply]
      unfold huangFillingOrbital
      apply sum_nonneg
      intro γ _
      have hp := ((A.bordered.realize h a k hs _ hx X).model.curves.representative γ).period_pos
      change 0 < (A.bordered.realize h a k hs _ hx X).model.curves.length γ at hp
      apply sum_nonneg
      intro ν _
      exact div_nonneg (mul_nonneg hp.le (hnn _)) (Real.sinh_nonneg_iff.mpr (by positivity))
    · unfold actualCarrierKernel
      apply sum_nonneg
      intro q _
      apply mul_nonneg (p.jacobian_nonneg _ (fun i => (hx i).le))
      unfold labeledBoundaryWeight cuspVolume wpVolume
      apply div_nonneg _ (by positivity)
      apply mul_nonneg
      · apply div_nonneg (by positivity)
        exact mul_nonneg (by positivity) (Nat.cast_nonneg _)
      · exact mul_nonneg (by positivity) (prod_nonneg (fun _ _ => by positivity))
  · rw [zero_mul]

/-- A carrier of strictly lower complexity than its ambient surface contributes
zero whenever the nonnegative test has support below its Euler threshold. -/
theorem integrated_carrier_above_support (hg : 3 ≤ g)
    (h a k : ℕ) (hs : Stable h (a + k)) (hk : 1 ≤ k)
    (hf : HuangTest f T B) (hnn : ∀ x, 0 ≤ f x)
    (hm : 2 * T / Real.pi < (carrierComplexity h a k : ℝ))
    (hg' : carrierComplexity h a k + 2 < 2 * g + n) :
    huangCarrierIntegral G A.bordered g n h a k hs f T = 0 := by
  let U := (carrierComplexity h a k : ℝ) * Real.pi / 2
  have hTU : T ≤ U := by
    dsimp [U]
    linarith [(div_lt_iff₀ Real.pi_pos).mp hm]
  have hU : U < Real.pi * ((g : ℝ) - 1 + (n : ℝ) / 2) := by
    have h : (carrierComplexity h a k : ℝ) + 2 < 2 * g + n := by exact_mod_cast hg'
    dsimp [U]
    linarith [mul_lt_mul_of_pos_right h Real.pi_pos]
  have hsum := integrated_carrier_excess G H A hg hf hTU hU
  have hmU : carrierComplexity h a k ≤ ⌊2 * U / Real.pi⌋₊ := by
    apply Nat.le_floor
    apply (le_div_iff₀ Real.pi_pos).mpr
    dsimp [U]
    linarith
  have hmT : ⌊2 * T / Real.pi⌋₊ < carrierComplexity h a k :=
    (Nat.floor_lt (div_nonneg (mul_nonneg (by norm_num) hf.1) Real.pi_pos.le)).mpr hm
  let q : HuangCarrierTypes U :=
    ⟨(⟨h, by unfold carrierComplexity at hmU; omega⟩,
      ⟨a, by unfold carrierComplexity at hmU; omega⟩,
      ⟨k, by unfold carrierComplexity at hmU; omega⟩), hk, hs, hmU⟩
  refine (sum_eq_zero_iff_of_nonneg ?_).mp hsum q (mem_filter.mpr ⟨mem_univ _, hmT⟩)
  intro t _
  unfold huangCarrierIntegral
  exact mul_nonneg (by positivity) (sum_nonneg fun p _ =>
    integrated_pattern_nonneg G H A g n _ _ _ t.property.2.1 hnn T p)

/-- The positivity argument also separates each individual pairing pattern
inside the original normalized carrier integral. -/
theorem integrated_pattern_above_support (hg : 3 ≤ g)
    (h a k : ℕ) (hs : Stable h (a + k)) (hk : 1 ≤ k)
    (hf : HuangTest f T B) (hnn : ∀ x, 0 ≤ f x)
    (hm : 2 * T / Real.pi < (carrierComplexity h a k : ℝ))
    (hg' : carrierComplexity h a k + 2 < 2 * g + n) (p : CarrierPattern k) :
    (∫ y in {y : p.Edge → ℝ | ∀ e, 0 < y e},
      huangCarrierFibre G A.bordered h a k hs (p.slotLengths y) f T *
        actualCarrierKernel G p g n h a (p.slotLengths y)) = 0 := by
  have hz := integrated_carrier_above_support G H A hg h a k hs hk hf hnn hm hg'
  unfold huangCarrierIntegral at hz
  have hfct : 0 < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  exact (sum_eq_zero_iff_of_nonneg (fun r _ =>
    integrated_pattern_nonneg G H A g n h a k hs hnn T r)).mp
      ((mul_eq_zero.mp hz).resolve_left (by positivity)) p (mem_univ p)

end WP.V5.Spectral.RecordsProof
