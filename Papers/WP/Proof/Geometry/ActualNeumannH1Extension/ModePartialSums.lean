import Papers.WP.Proof.Geometry.ActualNeumannH1Extension.ModeL2

/-! Actual symmetric integer cutoffs exhaust all modes. Their L2 Cauchy
property follows from the proved orthogonal series, on the SAME cell measure. -/

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace WP.V5.Stage1.FermiCollar

def symmetricModeCutoff (n : ℕ) : Finset ℤ := Finset.Icc (-(n : ℤ)) (n : ℤ)

theorem symmetricModeCutoff_exhaustive : Tendsto symmetricModeCutoff atTop atTop :=
  Finset.tendsto_Icc_neg

theorem contDiff_circleMode (k : ℤ) : ContDiff ℝ 1 (circleMode k) := by
  unfold circleMode
  exact ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)).mul
    contDiff_const).cexp

theorem contDiff_cylinderMode (k : ℤ) (u : ℝ → ℂ) (hu : ContDiff ℝ 1 u) :
    ContDiff ℝ 1 (cylinderMode k u) :=
  (hu.comp contDiff_fst).mul ((contDiff_circleMode k).comp contDiff_snd)

theorem continuous_finiteCylinderModes (s : Finset ℤ) (u : ℤ → ℝ → ℂ)
    (hu : ∀ k, Continuous (u k)) : Continuous (finiteCylinderModes s u) :=
  continuous_finsetSum s (fun k _ => continuous_cylinderMode k (u k) (hu k))

theorem contDiff_finiteCylinderModes (s : Finset ℤ) (u : ℤ → ℝ → ℂ)
    (hu : ∀ k, ContDiff ℝ 1 (u k)) : ContDiff ℝ 1 (finiteCylinderModes s u) :=
  ContDiff.sum (fun k _ => contDiff_cylinderMode k (u k) (hu k))

theorem finiteCylinderModes_toLp (lo hi : ℝ) (s : Finset ℤ) (u : ℤ → ℝ → ℂ)
    (hu : ∀ k, Continuous (u k)) :
    (continuous_memLp_modeCell lo hi _ (continuous_finiteCylinderModes s u hu)).toLp _ =
      ∑ k ∈ s, modeL2 lo hi k (u k) (hu k) := by
  apply Lp.ext
  have hf := (continuous_memLp_modeCell lo hi _
    (continuous_finiteCylinderModes s u hu)).coeFn_toLp
  have hs := (Lp.coeFn_finsetSum s (fun k => modeL2 lo hi k (u k) (hu k))).trans
    (eventuallyEq_sum (fun k _ =>
      (continuous_memLp_modeCell lo hi _ (continuous_cylinderMode k (u k) (hu k))).coeFn_toLp))
  filter_upwards [hf, hs] with p hp hq
  rw [hp, hq]
  simp only [finiteCylinderModes, Finset.sum_apply]

theorem finiteCylinderModes_L2_cauchy (lo hi : ℝ) (u : ℤ → ℝ → ℂ)
    (hu : ∀ k, Continuous (u k))
    (hs : Summable (fun k => modeL2 lo hi k (u k) (hu k))) :
    CauchySeq (fun n => (continuous_memLp_modeCell lo hi _
      (continuous_finiteCylinderModes (symmetricModeCutoff n) u hu)).toLp _) := by
  have ht := hs.hasSum.comp
    symmetricModeCutoff_exhaustive
  convert ht.cauchySeq using 1
  funext n
  exact finiteCylinderModes_toLp lo hi (symmetricModeCutoff n) u hu

theorem finiteCylinderModes_eLpNorm_cauchy (lo hi : ℝ) (u : ℤ → ℝ → ℂ)
    (hu : ∀ k, Continuous (u k))
    (hs : Summable (fun k => modeL2 lo hi k (u k) (hu k))) :
    ∀ epsilon : ℝ, 0 < epsilon → ∃ N : ℕ, ∀ m n : ℕ, N ≤ m → N ≤ n →
      eLpNorm (finiteCylinderModes (symmetricModeCutoff m) u -
        finiteCylinderModes (symmetricModeCutoff n) u) 2 (modeCellMeasure lo hi) <
          ENNReal.ofReal epsilon := by
  intro epsilon heps
  obtain ⟨N, hN⟩ := EMetric.cauchySeq_iff.mp
    (finiteCylinderModes_L2_cauchy lo hi u hu hs) (ENNReal.ofReal epsilon)
      (ENNReal.ofReal_pos.mpr heps)
  refine ⟨N, fun m n hm hn => ?_⟩
  simpa only [Lp.edist_toLp_toLp] using hN m hm n hn

end WP.V5.Stage1.FermiCollar
