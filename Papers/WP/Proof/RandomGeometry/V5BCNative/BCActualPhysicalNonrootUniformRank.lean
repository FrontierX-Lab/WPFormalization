import Papers.WP.Proof.RandomGeometry.V5BCNative.PhysicalContourCuspRankUniform

/-! A single uniform time gives the exact uniform local rank among an
original child's nonroot leaves, including the one-leaf case. -/

noncomputable section
set_option autoImplicit false

open Set MeasureTheory
open scoped unitInterval ENNReal

namespace WP.V5.Brownian.BC

/-- A uniform rank among `n+1` local leaves, using the same original
ceiling sampler wherever there are at least two leaves. -/
def physicalNonrootUniformRank (n : ℕ) (u : I) : Fin (n + 1) :=
  match n with
  | 0 => 0
  | m + 1 => originalFullCuspRank m u

theorem measurable_physicalNonrootUniformRank (n : ℕ) :
    Measurable (physicalNonrootUniformRank n) := by
  cases n with
  | zero => exact measurable_const
  | succ m => exact measurable_originalFullCuspRank m

/-- The continuous uniform phase samples exactly the original child's
uniform discrete physical mark. -/
theorem physicalNonrootUniformRank_map_uniform (n : ℕ) :
    (volume : Measure I).map (physicalNonrootUniformRank n) =
      (((n + 1 : ℕ) : ℝ≥0∞)⁻¹) • Measure.count := by
  cases n with
  | zero =>
    apply Measure.ext_of_singleton
    intro i
    have hi : i = 0 := by
      apply Fin.ext
      have h := i.isLt
      omega
    subst i
    rw [Measure.map_apply (measurable_physicalNonrootUniformRank 0) (measurableSet_singleton _),
      show physicalNonrootUniformRank 0 ⁻¹' {(0 : Fin 1)} = univ by
        ext u
        simp [physicalNonrootUniformRank],
      measure_univ, Measure.smul_apply, Measure.count_singleton]
    simp
  | succ m => exact originalFullCuspRank_map_uniform m

/-- The local rank's rescaled clock is uniformly within one true local
leaf spacing of the uniform phase that samples it. -/
theorem physicalNonrootUniformRank_time_error (n : ℕ) (u : I) :
    |((physicalNonrootUniformRank n u).val : ℝ) / ((n + 1 : ℕ) : ℝ) - (u : ℝ)| ≤
      1 / ((n + 1 : ℕ) : ℝ) := by
  cases n with
  | zero => simpa [physicalNonrootUniformRank, abs_of_nonneg u.property.1] using u.property.2
  | succ m => exact originalFullCuspRank_time_error m u

end WP.V5.Brownian.BC
