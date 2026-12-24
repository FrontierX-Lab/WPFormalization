import Papers.WP.Proof.Analysis.Painleve.CCH.ActualOriginalMiddleNegativePhase

/-! The actual compact primitive supplies every compact parameter set inside radius five. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace WP.Analysis.PainleveAngularReturn
open Complex Set Filter Metric MeasureTheory
open PainleveMiddleClockPhase PainleveRealClockPhase PainleveGlobalSlowFlow PainleveClockDomain
open PainleveGlobalPeriods PainleveGlobalUnivalence PainleveUnboundedSchwarz PainleveSchwarzMiddle
open PainleveOriginalSchwarz PainleveCardano PainleveNote9FullDomain PainleveNativeElliptic
open PainleveOriginalBulkQ PainleveBulkSchwarzPhase PainleveBulkAdiabatic PainleveFiniteBulk
open PainleveCompactReturn PainleveNearZeroReturn PainlevePositivePrefix PainlevePositiveSuffix
open PainleveCriticalSegment PainleveNativeEnergy PainleveNativeActual PainleveOriginalContour
open PainleveBorel
open scoped _root_.Topology

/-- This generic supplier is a direct specialization of the stronger old holomorphic primitive. -/
theorem exists_actual_compact_supplier_on (K : Set ℂ) (hK : IsCompact K)
    (hsub : K ⊆ compactReturnDomain) : ∃ a M R T C V : ℝ,
    0 < a ∧ 0 < M ∧ R = 8 * M ∧ 1 ≤ T ∧ 0 < C ∧ 0 < V ∧
    ∀ x : ℂ, upperEnergy x ∈ K → T ≤ ‖x‖ → x.im < -(R + 1) →
      OrdinaryUpperEntrance x → ∃ f : Fin 7 → PrefixSpace,
        IsActualCompactCycle a M (upperEnergy x) x f ∧
        ActualCompactStep C x (prefixCurveX x (f 6) 1) ∧
        (∀ i t, t ∈ Icc (0 : ℝ) 1 →
          (actualNativeSolution .upper (prefixCurveX x (f i) t) = -4 ↔
            (i = 0 ∧ t = 0) ∨ (i = 6 ∧ t = 1))) ∧
        ‖prefixCurveX x (f 6) 1 - x‖ ≤ V ∧
        ‖upperEnergy (prefixCurveX x (f 6) 1) - upperEnergy x‖ ≤ V / ‖x‖ := by
  obtain ⟨a, M, R, T, C, ha, hM, hR, hT, hC, hsupplier⟩ :=
    exists_actual_compact_positive_return K hK hsub
  obtain ⟨H, hHb⟩ := hK.exists_bound_of_continuousOn
    (compactStaticData_continuous.mono (hsub.trans compactReturnDomain_subset))
  let H' := max H 1
  let V := (H' + 2 * H' ^ 3 + C) + (2 * H' + 2 * H' ^ 2 + C) + 1
  have hH' : 1 ≤ H' := le_max_right _ _
  have hV : 0 < V := by dsimp [V]; positivity
  refine ⟨a, M, R, max T 1, C, V, ha, hM, hR, le_max_right _ _, hC, hV, ?_⟩
  intro x hx hTx hix hox
  have hx₁ : 1 ≤ ‖x‖ := (le_max_right T 1).trans hTx
  obtain ⟨f, hcycle, hne, hregular, hval, _hdomain, hderiv, hfirst,
    htime, henergy, _hQ, hQcorrected⟩ := hsupplier (upperEnergy x) x hx
      ((le_max_left _ _).trans hTx) hix hox.1 hox.2.1 hox.2.2
  have hstep : ActualCompactStep C x (prefixCurveX x (f 6) 1) :=
    ⟨⟨a, M, f, ha, hM, hcycle, rfl⟩, ⟨hregular, hval, hderiv⟩,
      hne, htime, henergy, hQcorrected⟩
  have hb (i : Fin 4) : ‖compactStaticData (upperEnergy x) i‖ ≤ H' :=
    (norm_le_pi_norm _ i).trans ((hHb _ hx).trans (le_max_left _ _))
  obtain ⟨hX, hS⟩ := compact_step_rough_bounds hH' hC.le hx₁ hstep (hb 0) (hb 1)
    (static_time_correction_bound hH' (hsub hx) hb)
  refine ⟨f, hcycle, hstep, hfirst, hX.trans ?_, hS.trans ?_⟩
  · dsimp [V]
    have hp : 0 ≤ 2 * H' + 2 * H' ^ 2 + C := by positivity
    linarith
  · apply div_le_div_of_nonneg_right _ (norm_nonneg x)
    dsimp [V]
    have hp : 0 ≤ H' + 2 * H' ^ 3 + C := by positivity
    linarith

/-- The physical lift stays O(1) from its actual initial zero on every one of its seven pieces. -/
lemma actual_compact_cycle_displacement {a M : ℝ} {s x : ℂ} {f : Fin 7 → PrefixSpace}
    (hf : IsActualCompactCycle a M s x f) (i : Fin 7) (t : ℝ) :
    ‖prefixCurveX x (f i) t - x‖ ≤ 7 * M := by
  have hn := (norm_le_pi_norm (prefixCurveState (f i) t) 0).trans
    ((prefixCurveState_norm (f i) t).trans (hf.2.2 i).1)
  simpa only [prefixCurveX, add_sub_cancel_left] using hn

end WP.Analysis.PainleveAngularReturn
