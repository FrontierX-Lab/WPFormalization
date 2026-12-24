import Papers.WP.Proof.Analysis.Painleve.CCH.ActualCompactSchwarzClock

/-! Uniform actual Schwarz phase on the same already constructed macroscopic
block.  The bulk period product is retained as its actual coefficient. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace WP.Analysis.PainleveBulkSchwarzPhase
open Complex Set Filter Metric MeasureTheory Finset
open PainleveBulkAdiabatic PainleveGlobalPeriods PainleveUnboundedSchwarz
open PainleveFiniteBulk PainleveCompactReturn PainlevePositivePrefix PainleveNearZeroReturn
open PainlevePositiveSuffix PainleveCriticalSegment PainleveNativeElliptic
open PainleveNote9FullDomain PainleveOriginalSchwarz PainleveInitialMatching
open PainleveNativeEnergy PainleveNativeActual PainleveOriginalContour
open scoped _root_.Topology

/-- The true discrete phase defect; Q0 is x*Jg(upperEnergy x). -/
def actualBulkSchwarzPhaseError (next : ℂ → ℂ) (x : ℂ) (k : ℕ) : ℂ :=
  globalOriginalSchwarz (upperEnergy (compactOrbit next x k)) -
    globalOriginalSchwarz (upperEnergy x) -
      (48 * (Real.pi : ℂ) * I / (5 * x * globalOriginalJ (upperEnergy x))) * (k : ℂ)

lemma actual_block_schwarz_phase_bound {ζ a C K B : ℝ} (hζ : 0 < ζ)
    (hζsmall : ζ ≤ 1 / 16) (ha : 0 < a) {next : ℂ → ℂ} {x : ℂ}
    (hx : 0 < ‖x‖) (hs : upperEnergy x ∈ fixedBulkCompact ζ)
    {f : PrefixSpace} (hb : IsActualAdiabaticBlock ζ a C K B next x f)
    {k : ℕ} (hk : k ≤ macroCount a ‖x‖) :
    ‖actualBulkSchwarzPhaseError next x k‖ ≤ boundaryLipschitzConstant * K / ‖x‖ := by
  let ρ := ‖x‖
  let y := compactScaledState ρ x
  let t := (k : ℝ) / ρ
  have hρ : 0 < ρ := hx
  have hz : ‖x / (ρ : ℂ)‖ = 1 := by
    rw [norm_div, norm_real, Real.norm_eq_abs, abs_of_pos hρ, div_self hx.ne']
  have hf : IsUnitSlowFlow a (flowRadius ζ) B
      (slowState (upperEnergy x) (x / (ρ : ℂ))) f := hb.1
  have ht : t ∈ Icc (0 : ℝ) a := by
    refine ⟨div_nonneg (Nat.cast_nonneg k) hρ.le, (div_le_iff₀ hρ).mpr ?_⟩
    have hh : (macroCount a ρ : ℝ) ≤ a * ρ := Nat.floor_le (mul_nonneg ha.le hρ.le)
    exact (show (k : ℝ) ≤ (macroCount a ρ : ℝ) by exact_mod_cast hk).trans hh
  have hclock := physical_slow_schwarz_clock hζ hζsmall ha hs hz hf ht
  have hu : t / a ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg ht.1 ha.le, (div_le_one ha).mpr ht.2⟩
  have hslow := (unit_slow_actual_domain hζ hζsmall hs hz hf (t / a)).1
  have hactual := (hb.2.2.1 k hk).2.1
  have hactualH := (compactReturnDomain_subset (bulkOuter_domain hζ hζsmall hactual)).1
  have hslowH : 0 < (slowTrajectory a y f t 0).im := hslow.1
  have hshadow := hb.2.2.2.2.1 k hk
  have hcomponent := (norm_le_pi_norm
    (compactScaledState ρ (compactOrbit next x k) - slowTrajectory a y f t) 0).trans hshadow
  change ‖upperEnergy (compactOrbit next x k) - slowTrajectory a y f t 0‖ ≤ K / ρ
    at hcomponent
  have hL := (globalSchwarz_norm_sub_le hactualH hslowH).trans
    (mul_le_mul_of_nonneg_left hcomponent boundaryLipschitzConstant_pos.le)
  have hρn : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  have hxn : x ≠ 0 := norm_pos_iff.mp hx
  have hJ0 := globalOriginalJ_ne_zero (compactReturnDomain_subset
    (bulkOuter_domain hζ hζsmall (fixedBulk_mem_outer hζ.le hs))).1
  have hfreq : slowSchwarzFrequency (upperEnergy x) (x / (ρ : ℂ)) * (t : ℂ) =
      (48 * (Real.pi : ℂ) * I / (5 * x * globalOriginalJ (upperEnergy x))) * (k : ℂ) := by
    dsimp [slowSchwarzFrequency, t]
    push_cast
    field_simp [hρn, hxn, hJ0]
  rw [hfreq] at hclock
  change globalOriginalSchwarz (slowTrajectory a y f t 0) = _ at hclock
  rw [hclock] at hL
  convert hL using 1
  · unfold actualBulkSchwarzPhaseError
    congr 1
    ring
  · ring

/-- The exact original family and all of its earlier ordinary data are retained. -/
theorem exists_actual_bulk_schwarz_phase_block :
    ∃ (ζ R a C K B P : ℝ) (w x : ℕ → ℂ) (N₀ : ℕ)
      (p : ℕ → Fin 3 → PrefixSpace) (c : ℕ → PrefixSpace)
      (q : ℕ → Fin 3 → PrefixSpace) (τ : ℕ → ℕ) (next : ℂ → ℂ) (f : ℕ → PrefixSpace),
      0 < ζ ∧ ζ ≤ 1 / 16 ∧ 0 < R ∧ 0 < a ∧ 0 < C ∧ 0 < K ∧ 0 < B ∧ 0 < P ∧
      IsCompact (fixedBulkCompact ζ) ∧ fixedBulkCompact ζ ⊆ compactReturnDomain ∧
      HasOriginalMatchingData w x N₀ ∧
      (∀ n : ℕ, ¬BulkInitialBudget ζ R (firstReturnPoint x p c q n) → τ n = 0) ∧
      (∀ᶠ n : ℕ in atTop,
        IsActualSevenPieceCycle (x n) (upperEnergy (x n)) (p n) (c n) (q n) ∧
        BulkInitialBudget ζ R (firstReturnPoint x p c q n) ∧
        IsActualFiniteBulkExit ζ (firstReturnPoint x p c q n) (τ n) ∧ 2 ≤ 1 + τ n ∧
        IsActualAdiabaticBlock ζ a C K B next (originalBulkPoint ζ x p c q τ n) (f n)) ∧
      Tendsto (fun n => ‖originalBulkPoint ζ x p c q τ n‖) atTop atTop ∧
      Tendsto (fun n => (originalBulkPoint ζ x p c q τ n).im) atTop atBot ∧
      Tendsto (fun n => bulkCenteredEnergyDefect ζ (firstReturnPoint x p c q n) (τ n))
        atTop (𝓝 0) ∧
      Tendsto (fun n => macroCount a ‖originalBulkPoint ζ x p c q τ n‖) atTop atTop ∧
      Tendsto (fun n => (macroCount a ‖originalBulkPoint ζ x p c q τ n‖ : ℝ) /
        ‖originalBulkPoint ζ x p c q τ n‖) atTop (𝓝 a) ∧
      Tendsto (fun n => correctedCompactQ (compactOrbit next (originalBulkPoint ζ x p c q τ n))
        (macroCount a ‖originalBulkPoint ζ x p c q τ n‖) -
          correctedCompactQ (compactOrbit next (originalBulkPoint ζ x p c q τ n)) 0)
        atTop (𝓝 0) ∧
      (∀ᶠ n : ℕ in atTop, ∀ k ≤ macroCount a ‖originalBulkPoint ζ x p c q τ n‖,
        ‖actualBulkSchwarzPhaseError next (originalBulkPoint ζ x p c q τ n) k‖ ≤
          P / ‖originalBulkPoint ζ x p c q τ n‖) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
        ∀ k ≤ macroCount a ‖originalBulkPoint ζ x p c q τ n‖,
          ‖actualBulkSchwarzPhaseError next (originalBulkPoint ζ x p c q τ n) k‖ < ε) := by
  obtain ⟨ζ, R, a, C, K, B, w, x, N₀, p, c, q, τ, next, f,
    hζ, hζsmall, hR, ha, hC, hK, hB, hcompact, hsub, hm, hback,
    hparent, hNorm, hIm, hdefect, hcount, hratio, hQ⟩ := exists_actual_bulk_adiabatic_block
  let P := boundaryLipschitzConstant * K
  have hP : 0 < P := mul_pos boundaryLipschitzConstant_pos hK
  let b := originalBulkPoint ζ x p c q τ
  have hphase : ∀ᶠ n : ℕ in atTop, ∀ k ≤ macroCount a ‖b n‖,
      ‖actualBulkSchwarzPhaseError next (b n) k‖ ≤ P / ‖b n‖ := by
    filter_upwards [hparent, hNorm.eventually_gt_atTop 0] with n hn hpn
    have hs := (bulk_exit_ordinary_start hn.2.2.1).2.2.2
    intro k hk
    exact actual_block_schwarz_phase_bound hζ hζsmall ha hpn hs hn.2.2.2.2 hk
  have hbudget : Tendsto (fun n => P / ‖b n‖) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero, Function.comp_def] using
      (tendsto_const_nhds (x := P)).mul (tendsto_inv_atTop_zero.comp hNorm)
  refine ⟨ζ, R, a, C, K, B, P, w, x, N₀, p, c, q, τ, next, f,
    hζ, hζsmall, hR, ha, hC, hK, hB, hP, hcompact, hsub, hm, hback,
    hparent, hNorm, hIm, hdefect, hcount, hratio, hQ, hphase, ?_⟩
  intro ε hε
  filter_upwards [hphase, hbudget.eventually_lt_const hε] with n hn he
  intro k hk
  exact (hn k hk).trans_lt he

end WP.Analysis.PainleveBulkSchwarzPhase
