import Papers.WP.Proof.Spectral.Huang.MeanSource.ActualCorrection.PhysicalCutoffMean

/-! The literal subquarter eigenvalue deficits, their Borel enumeration
and their equality to the physical trace test. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
universe u v w
namespace WP.V5.Spectral.ActualMeanCorrection

open WP.External CriticalMeanProof CriticalMeanSource DetectorProof
open WP.V5.Spectral.ActualMovingTests WP.V5.Spectral.NativeFullAssembly
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next WP.V5.Task2.CriticalMoving.Wrappers
open Real Filter MeasureTheory Set
open scoped _root_.Topology ENNReal

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P} {H : HyperbolicCurveGeometry.{u,v,w} G}
    (S : SpectralGeometry H)

def physicalSpectralDeficit {g n : ℕ} (X : G.Moduli g n (fun _=>0)) (j : ℕ) : ℝ :=
  max 0 (1/4-(S.positiveEigenvalue X j).getD (1/4))

theorem physicalSpectralDeficit_bounds {g n : ℕ} (X : G.Moduli g n (fun _=>0)) (j : ℕ) :
    0 ≤ physicalSpectralDeficit S X j ∧ physicalSpectralDeficit S X j ≤ 1/4 := by
  refine ⟨le_max_left _ _,max_le (by norm_num) ?_⟩
  cases h : S.positiveEigenvalue X j with
  | none => norm_num
  | some ell =>
      simp only [Option.getD_some]
      linarith only [S.positive X j ell h]

theorem physicalSpectralDeficit_measurable (g n j : ℕ) :
    Measurable (fun X : G.Moduli g n (fun _=>0) => physicalSpectralDeficit S X j) := by
  apply measurable_of_Ioi
  intro a
  by_cases ha : a < 0
  · convert MeasurableSet.univ using 1
    ext X
    exact ⟨fun _ => mem_univ _,fun _ => ha.trans_le (physicalSpectralDeficit_bounds S X j).1⟩
  · convert S.measurable_lt g n j (1/4-a) using 1
    ext X
    simp only [preimage,mem_ofPred_eq,mem_Ioi,physicalSpectralDeficit,lt_max_iff,ha,false_or]
    cases h : S.positiveEigenvalue X j with
    | none => simp [ha]
    | some ell =>
        simp only [Option.getD_some,Option.some.injEq]
        constructor
        · intro hh
          exact ⟨ell,rfl,by linarith only [hh]⟩
        · rintro ⟨_,rfl,hh⟩
          linarith only [hh]

theorem physicalSpectralDeficit_finite_ge {A : HuangCarrierGeometry G H}
    (R : HuangSpectralRealization G H A S) {g n : ℕ} (X : G.Moduli g n (fun _=>0))
    (d : ℝ) (hd : 0 < d) :
    {j : ℕ | d ≤ physicalSpectralDeficit S X j}.Finite := by
  refine (R.finite_below g n X (1/4-d) (sub_lt_self _ hd)).subset ?_
  intro j hj
  change d ≤ max 0 (1/4-(S.positiveEigenvalue X j).getD (1/4)) at hj
  have h' : d ≤ 1/4-(S.positiveEigenvalue X j).getD (1/4) :=
    (le_max_iff.mp hj).resolve_left (not_le_of_gt hd)
  cases h : S.positiveEigenvalue X j with
  | none =>
      simp only [h,Option.getD_none,sub_self] at h'
      exact (hd.not_ge h').elim
  | some ell =>
      simp only [h,Option.getD_some] at h'
      exact ⟨ell,h,by linarith only [h']⟩

def physicalSpectralStatistic {g n : ℕ} (X : G.Moduli g n (fun _=>0)) (f : ℝ → ℝ) : ℝ :=
  ∑' j : ℕ, f (physicalSpectralDeficit S X j)

theorem physicalSpectralStatistic_eq_trace {g n : ℕ} (X : G.Moduli g n (fun _=>0))
    (B : HuangBump) (χ : ℝ → ℝ) (hχ : χ 0 = 0) (t : ℝ) (ht : 0 < t) :
    physicalSpectralStatistic S X (fun d => χ (d/t)) =
      exceptionalStatistic S B X (fun x=>x*actualMovingTraceXi B χ (sqrt t) x) := by
  apply tsum_congr
  intro j
  unfold exceptionalTerm physicalSpectralDeficit
  cases h : S.positiveEigenvalue X j with
  | none => simp [hχ]
  | some ell =>
      have hp := S.positive X j ell h
      change χ ((max 0 (1/4-ell))/t) =
        if 0 < ell ∧ ell < 1/4 then (exceptionalMultiplier B ell)*actualMovingTraceXi B χ (sqrt t) (exceptionalMultiplier B ell) else 0
      by_cases hq : ell < 1/4
      · rw [ite_eq_left (And.intro hp hq),actual_moving_trace_test_eval B χ (sqrt t) ell hχ hp hq,sq_sqrt ht.le,
          max_eq_right (sub_nonneg.mpr hq.le)]
      · rw [ite_eq_right (fun hh => hq hh.2),max_eq_left (sub_nonpos.mpr (le_of_not_gt hq)),zero_div,hχ]

theorem physicalSpectralStatistic_eq_finset {A : HuangCarrierGeometry G H}
    (R : HuangSpectralRealization G H A S) {g n : ℕ} (X : G.Moduli g n (fun _=>0))
    (d : ℝ) (hd : 0 < d) (f : ℝ → ℝ) (hF : ∀ x, x < d → f x = 0) :
    physicalSpectralStatistic S X f =
      ∑ j ∈ (physicalSpectralDeficit_finite_ge S R X d hd).toFinset, f (physicalSpectralDeficit S X j) := by
  classical
  apply tsum_eq_sum
  intro j hj
  apply hF
  exact lt_of_not_ge (fun h => hj ((Finite.mem_toFinset _).mpr h))

end WP.V5.Spectral.ActualMeanCorrection
