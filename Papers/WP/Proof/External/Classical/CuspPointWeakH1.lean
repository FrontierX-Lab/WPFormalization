import Papers.WP.Proof.Analysis.CuspPointH1.NullPoint
import Papers.WP.Proof.Analysis.CuspPointH1.ScaledCompactTests
import Papers.WP.Proof.Analysis.CuspPointH1.SmallSupportPairing

noncomputable section
set_option autoImplicit false

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace WP.V5.Spectral.CuspPointH1.Classical

open WP.V5.Stage1.FermiCollar.ClassicalTargets

private theorem integrate_compact_test {Ω : Set Plane} {f : Plane → ℂ}
    (hf : MemLp f 2 (volume.restrict Ω)) {a : Plane → ℝ}
    (ha : Continuous a) (hc : HasCompactSupport a) :
    Integrable (fun p ↦ a p • f p) (volume.restrict Ω) := by
  let : ENNReal.HolderTriple 2 2 1 := holderTriple_two_two
  have ha2 : MemLp a 2 (volume.restrict Ω) := ha.memLp_of_hasCompactSupport hc
  exact memLp_one_iff_integrable.mp (ha2.smul hf)

private theorem extend_disk_test {f g : Plane → ℂ}
    (hf : MemLp f 2 (volume.restrict unitDisk))
    (hg : MemLp g 2 (volume.restrict unitDisk)) (v : Plane)
    (h : ∀ φ : Plane → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ puncturedUnitDisk →
        (∫ p in puncturedUnitDisk, fderiv ℝ φ p v • f p) =
          -(∫ p in puncturedUnitDisk, φ p • g p))
    (φ : Plane → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφs : tsupport φ ⊆ unitDisk) :
    (∫ p in unitDisk, fderiv ℝ φ p v • f p) = -(∫ p in unitDisk, φ p • g p) := by
  obtain ⟨c, hc, e, he, heφ, he0, hBall, hVal, hDeriv⟩ :=
    exists_scaled_compact_tests φ hφ hφc v
  have hec (n : ℕ) : HasCompactSupport (e n) :=
    hφc.of_isClosed_subset (isClosed_tsupport _) (heφ n)
  have hdc (a : Plane → ℝ) (ha : ContDiff ℝ ∞ a) : Continuous (fun p ↦ fderiv ℝ a p v) :=
    (ha.continuous_fderiv (by simp)).clm_apply continuous_const
  have hlimφ := tendsto_integral_smul_of_shrinking_support Measure.restrict_le_self hg hc e
    (fun n ↦ (he n).continuous) hBall hVal
  have hlimd := tendsto_integral_smul_of_shrinking_support Measure.restrict_le_self hf hc
    (fun n p ↦ fderiv ℝ (e n) p v) (fun n ↦ hdc _ (he n))
    (fun n ↦ (tsupport_fderiv_apply_subset ℝ v).trans (hBall n)) hDeriv
  have hCut (n : ℕ) :
      (∫ p in unitDisk, fderiv ℝ φ p v • f p) - (∫ p in unitDisk, fderiv ℝ (e n) p v • f p) =
        -((∫ p in unitDisk, φ p • g p) - (∫ p in unitDisk, e n p • g p)) := by
    have hCutSupport : tsupport (fun p ↦ φ p - e n p) ⊆ puncturedUnitDisk :=
      (he0 n).trans (sdiff_subset_sdiff_left hφs)
    have hCutCompact := hφc.of_isClosed_subset (isClosed_tsupport _) ((he0 n).trans sdiff_subset)
    have hTest := h _ (hφ.sub (he n)) hCutCompact hCutSupport
    rw [Rebase.punctured_restrict_eq] at hTest
    have hDiff (p : Plane) : fderiv ℝ (fun q ↦ φ q - e n q) p v • f p =
        fderiv ℝ φ p v • f p - fderiv ℝ (e n) p v • f p := by
      rw [fderiv_fun_sub (hφ.differentiable (by simp) p) ((he n).differentiable (by simp) p),
        sub_apply, sub_smul]
    simp_rw [hDiff, sub_smul] at hTest
    rw [integral_sub (integrate_compact_test hf (hdc _ hφ) (hφc.fderiv_apply ℝ v))
        (integrate_compact_test hf (hdc _ (he n)) ((hec n).fderiv_apply ℝ v)),
      integral_sub (integrate_compact_test hg hφ.continuous hφc)
        (integrate_compact_test hg (he n).continuous (hec n))] at hTest
    exact hTest
  have hL : Tendsto (fun n ↦
      (∫ p in unitDisk, fderiv ℝ φ p v • f p) - (∫ p in unitDisk, fderiv ℝ (e n) p v • f p))
      atTop (𝓝 (∫ p in unitDisk, fderiv ℝ φ p v • f p)) := by
    simpa using tendsto_const_nhds.sub hlimd
  have hR : Tendsto (fun n ↦ -((∫ p in unitDisk, φ p • g p) - (∫ p in unitDisk, e n p • g p)))
      atTop (𝓝 (-(∫ p in unitDisk, φ p • g p))) := by
    simpa using (tendsto_const_nhds.sub hlimφ).neg
  exact tendsto_nhds_unique_of_forall hL hR hCut

/-- The point is null for the original disk measure. The punctured integration
by parts extends with the same two weak derivatives by shrinking compact tests. -/
theorem fixed_disk_point_removability : FixedDiskPointRemovabilityTarget := by
  rintro f ⟨hf, gx, gy, hx, hy, hg⟩
  rw [Rebase.punctured_restrict_eq] at hf hx hy
  refine ⟨hf, gx, gy, hx, hy, ?_⟩
  refine ⟨locallyIntegrableOn_of_locallyIntegrable_restrict (hf.locallyIntegrable (by norm_num)),
    locallyIntegrableOn_of_locallyIntegrable_restrict (hx.locallyIntegrable (by norm_num)),
    locallyIntegrableOn_of_locallyIntegrable_restrict (hy.locallyIntegrable (by norm_num)), ?_⟩
  intro φ hφ hφc hφs
  have hxTest := extend_disk_test hf hx (1, 0) (fun a ha hac has ↦ by
    simpa [Complex.real_smul, mul_comm, testX] using (hg.2.2.2 a ha hac has).1) φ hφ hφc hφs
  have hyTest := extend_disk_test hf hy (0, 1) (fun a ha hac has ↦ by
    simpa [Complex.real_smul, mul_comm, testY] using (hg.2.2.2 a ha hac has).2) φ hφ hφc hφs
  exact ⟨by simpa [Complex.real_smul, mul_comm, testX] using hxTest,
    by simpa [Complex.real_smul, mul_comm, testY] using hyTest⟩

end WP.V5.Spectral.CuspPointH1.Classical
