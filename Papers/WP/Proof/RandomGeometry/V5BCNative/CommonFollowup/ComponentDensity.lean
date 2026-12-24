import Papers.WP.Proof.RandomGeometry.V5BCNative.CommonFollowup.KernelMeasurability

/-! Exact ordinary critical-cell disintegration and one-step density algebra.
These facts use the actual coefficients and functions; no probability or
finite/infinite RN conclusion is assumed. -/
noncomputable section
namespace WP.V5.Brownian.BC.Common.Followup
open MeasureTheory Set
open scoped ENNReal

def sideCellWeight (a : ℝ) (s : Shape) : ℝ≥0∞ :=
  ENNReal.ofReal xiCrit ^ s.numLeaves / ENNReal.ofReal (Fcrit a)

def sideCellComponent (a : ℝ) (s : Shape) : Measure (Coordinates s) :=
  sideCellWeight a s • cellMeasure a s

/-- The finite-child critical law is exactly the sum of its actual cells.
This includes all incoming real a and does not assume mass one. -/
theorem criticalTreeMeasure_eq_cells (a : ℝ) :
    criticalTreeMeasure a = Measure.sum (fun s : Shape =>
      (sideCellComponent a s).map (Sigma.mk s)) := by
  ext A hA
  rw [criticalTreeMeasure, Measure.smul_apply, Measure.sum_apply _ hA,
    Measure.sum_apply _ hA]
  simp only [Measure.smul_apply, smul_eq_mul]
  rw [← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro s
  simp only [sideCellComponent, Measure.map_smul _ (WP.V5.BC.measurable_sigma_inclusion s).aemeasurable,
    Measure.smul_apply, smul_eq_mul, sideCellWeight, div_eq_mul_inv]
  ac_rfl

/-- The F cancellation in one oriented split, with the true finite-cell power.
The continuation product z can be arbitrary: nonnegative leading factors
suffice for the ENNReal ofReal multiplication identities. -/
theorem oriented_density_product (θ : SpineType) (a b : ℝ)
    (ha : a ∈ Ico 0 Real.pi) (hb : b ∈ Ico 0 Real.pi)
    (hlo : θ.val < a + b) (hhi : a + b < Real.pi) (k : ℕ) (z : ℝ) :
    ENNReal.ofReal ((Fcrit a * H b / H θ.val) * (xiCrit ^ k / Fcrit a) * z) =
      ENNReal.ofReal (orientedSplitDensity θ.val a b) *
        (ENNReal.ofReal xiCrit ^ k / ENNReal.ofReal (Fcrit a)) * ENNReal.ofReal z := by
  have hFa : 0 < Fcrit a := by
    rw [← legacy_F]
    exact WP.V5.BC.criticalF_pos a ⟨ha.1, ha.2.le⟩
  have hHb : 0 < H b := by
    rw [← legacy_H]
    exact WP.V5.BC.criticalH_pos b hb
  have hHθ : 0 < H θ.val := by
    rw [← legacy_H]
    exact WP.V5.BC.criticalH_pos θ.val θ.property
  have hξ : 0 < xiCrit := by rw [← legacy_xi]; exact WP.V5.BC.criticalXi_pos
  have hd : 0 ≤ Fcrit a * H b / H θ.val := by positivity
  have hw : 0 ≤ xiCrit ^ k / Fcrit a := by positivity
  rw [ENNReal.ofReal_mul (mul_nonneg hd hw), ENNReal.ofReal_mul hd,
    ENNReal.ofReal_div_of_pos hFa, ENNReal.ofReal_pow hξ.le]
  have hdom : 0 ≤ a ∧ 0 ≤ b ∧ θ.val < a + b ∧ a + b < Real.pi :=
    ⟨ha.1, hb.1, hlo, hhi⟩
  rw [orientedSplitDensity, ite_eq_left hdom]

end WP.V5.Brownian.BC.Common.Followup
