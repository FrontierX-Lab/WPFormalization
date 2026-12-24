import Papers.WP.Proof.Spectral.OperatorFormCore.Specification
import Papers.WP.Proof.Spectral.OperatorFormCore.ShiftedCoreDense
import Papers.WP.Proof.Spectral.OperatorFormCore.PositiveFormScores
import Mathlib.Analysis.SpecificLimits.Basic

noncomputable section
set_option autoImplicit false

open Filter Set
open scoped ENNReal Topology

namespace WP.V5.Spectral.OperatorFormCore.Classical

/-- A dense graph subspace approximates every vector of finite dual energy
in mass and in the original extended form. Positive shifts of the graph
produce the approximants directly in that subspace. -/
theorem nonnegative_selfAdjoint_form_core : NonnegativeSelfAdjointFormCoreTarget := by
  intro E _ _ _ A hA hPos D hD hDC u hu
  let M : ℝ := (dualEnergy A u).toReal
  have hM : 0 ≤ M := ENNReal.toReal_nonneg
  have hMf : dualEnergy A u ≠ ∞ := hu.ne
  have hM_eq : ENNReal.ofReal M = dualEnergy A u := ENNReal.ofReal_toReal hMf
  have hScore (v : A.domain) : formScore A u v ≤ M :=
    (ENNReal.ofReal_le_iff_le_toReal hMf).mp
      (le_iSup (fun w : A.domain ↦ ENNReal.ofReal (formScore A u w)) v)
  let a (n : ℕ) : ℝ := (n : ℝ) + 1
  have ha (n : ℕ) : 1 ≤ a n := by dsimp [a]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have ha0 (n : ℕ) : 0 < a n := zero_lt_one.trans_le (ha n)
  have haTop : Tendsto a atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have haInv : Tendsto (fun n ↦ (a n)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp haTop
  have haInvSq : Tendsto (fun n ↦ (a n ^ 2)⁻¹) atTop (𝓝 0) := by
    simpa [inv_pow] using haInv.pow 2
  have hApprox (n : ℕ) : ∃ p : D,
      ‖p.val.2 + ((a n ^ 2 : ℝ) : ℂ) • p.val.1 - ((a n ^ 2 : ℝ) : ℂ) • u‖ < 1 := by
    have hpos : 0 < a n ^ 2 := by positivity
    have hd := shifted_graph_core_dense A hA hPos D hDC (a n ^ 2) hpos
    obtain ⟨z, ⟨p, rfl⟩, hz⟩ := Metric.mem_closure_iff.mp
      (hd (((a n ^ 2 : ℝ) : ℂ) • u)) 1 zero_lt_one
    exact ⟨p, by simpa [dist_eq_norm, norm_sub_rev] using hz⟩
  choose p hp using hApprox
  have hV (n : ℕ) : ∃ v : A.domain, (v : E) = (p n).val.1 ∧ A v = (p n).val.2 :=
    A.mem_graph_iff.mp (hD (p n).prop)
  choose v hv hAv using hV
  have hEst (n : ℕ) := positive_shift_score_estimate A u (v n) (a n) (ha n)
    (hPos (v n)) M hM (hScore (v n)) (by simpa only [hv, hAv] using hp n)
  have hVL : Tendsto (fun n ↦ (v n : E)) atTop (𝓝 u) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (g := fun n ↦ (M + 3) / a n) (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) ?_
    · rw [norm_sub_rev]
      exact (hEst n).1
    · simpa only [div_eq_mul_inv, mul_zero] using haInv.const_mul (M + 3)
  have hQle (n : ℕ) : formQuadratic A (v n) ≤ M + (a n ^ 2)⁻¹ := by
    linarith only [(hEst n).2, hScore (v n)]
  have hQlim : Tendsto (fun n ↦ formQuadratic A (v n)) atTop (𝓝 M) := by
    apply tendsto_order.2
    constructor
    · intro c hc
      by_cases hcn : c < 0
      · exact .of_forall fun n ↦ hcn.trans_le (hPos (v n))
      · have hcut : ENNReal.ofReal c < dualEnergy A u := by
          rw [← hM_eq]
          exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (le_of_not_gt hcn)).mpr hc
        obtain ⟨w, hw⟩ := lt_iSup_iff.mp hcut
        have hw' : c < formScore A u w :=
          (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (le_of_not_gt hcn)).mp hw
        have hcont : Continuous (fun x : E ↦ formScore A x w) := by
          unfold formScore
          fun_prop
        have hLim := (hcont.continuousAt (x := u)).tendsto.comp hVL
        filter_upwards [(tendsto_order.1 hLim).1 c hw'] with n hn
        exact hn.trans_le (formScore_le_quadratic A hA hPos (v n) w)
    · intro c hc
      have hLim : Tendsto (fun n ↦ M + (a n ^ 2)⁻¹) atTop (𝓝 M) := by
        simpa using tendsto_const_nhds.add haInvSq
      filter_upwards [(tendsto_order.1 hLim).2 c hc] with n hn
      exact (hQle n).trans_lt hn
  have hLimitScore : Tendsto (fun n ↦ formScore A u (v n)) atTop (𝓝 M) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ tendsto_const_nhds
      (fun n ↦ (hEst n).2) (fun n ↦ hScore (v n))
    simpa using hQlim.sub haInvSq
  have hPhi (w : A.domain) : dualEnergy A (w : E) = ENNReal.ofReal (formQuadratic A w) := by
    refine le_antisymm (iSup_le fun z ↦ ENNReal.ofReal_le_ofReal (formScore_le_quadratic A hA hPos w z)) ?_
    have hs : formScore A (w : E) w = formQuadratic A w := by unfold formScore formQuadratic; ring
    rw [← hs]
    exact le_iSup (fun z : A.domain ↦ ENNReal.ofReal (formScore A (w : E) z)) w
  have hTail (n : ℕ) : dualEnergy A (u - (v n : E)) ≤ ENNReal.ofReal (M - formScore A u (v n)) := by
    refine iSup_le fun w ↦ ENNReal.ofReal_le_ofReal ?_
    change formScore A (u - (v n : E)) w ≤ M - formScore A u (v n)
    linarith only [formScore_translate A hA u (v n) w, hScore (v n + w)]
  have hTailLim : Tendsto (fun n ↦ dualEnergy A (u - (v n : E))) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ ↦ zero_le) hTail
    have hConst : Tendsto (fun _ : ℕ ↦ M) atTop (𝓝 M) := tendsto_const_nhds
    simpa using ENNReal.tendsto_ofReal (hConst.sub hLimitScore)
  have hEnergyL : Tendsto (fun n ↦ dualEnergy A (v n : E)) atTop (𝓝 (dualEnergy A u)) := by
    simpa only [hPhi, hM_eq] using ENNReal.tendsto_ofReal hQlim
  exact ⟨p, by simpa only [hv] using hVL, by simpa only [hv] using hTailLim,
    by simpa only [hv] using hEnergyL⟩

end WP.V5.Spectral.OperatorFormCore.Classical
