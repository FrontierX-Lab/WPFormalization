import Papers.WP.Proof.RandomGeometry.V5BCNative.RedSlots.SectorMass

/-! The K+1 over K factor is an OWN consequence of equidistribution of the
actual red-leaf sectors, for the SAME native measure. It is neither inserted
in a weight nor supplied by an external BC law field. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace WP.V5.Brownian.BC.RedSlots
open WP.V5.Brownian.BC.Geometry Common VertexRoot CyclicReroot

theorem measure_red_factor (μ : Measure RootBlobSeed)
    (hmap : μ.map successorRootBlob = μ) (K : ℕ) (hK : 0 < K) :
    μ (redDegreeSet K) = ((K+1 : ℕ) : ℝ≥0∞) / (K : ℝ≥0∞) * μ (blackRootRedSet K) := by
  rw [measure_red_degree μ hmap,measure_black_root_red μ hmap]
  have h0 : (K : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hK)
  have ht : (K : ℝ≥0∞) ≠ ∞ := by simp
  symm
  calc
    _ = ((K+1 : ℕ) : ℝ≥0∞) * ((K : ℝ≥0∞)⁻¹ * K) * μ (redSector K 0) := by
      rw [div_eq_mul_inv]
      ac_rfl
    _ = _ := by rw [ENNReal.inv_mul_cancel h0 ht,mul_one]

theorem actual_rootPatch_red_factor (K : ℕ) (hK : 0 < K) :
    rootPatchMeasure (redDegreeSet K) =
      ((K+1 : ℕ) : ℝ≥0∞) / (K : ℝ≥0∞) * rootPatchMeasure (blackRootRedSet K) :=
  measure_red_factor rootPatchMeasure successorRootBlob_rootPatch_map K hK

theorem actual_biasedRootPatch_red_factor (K : ℕ) (hK : 0 < K) :
    biasedRootPatchMeasure (redDegreeSet K) =
      ((K+1 : ℕ) : ℝ≥0∞) / (K : ℝ≥0∞) * biasedRootPatchMeasure (blackRootRedSet K) :=
  measure_red_factor biasedRootPatchMeasure successorRootBlob_biasedRootPatch_map K hK

theorem actual_rootPatchQ_red_factor (K : ℕ) (hK : 0 < K) :
    rootPatchQ (redDegreeSet K) =
      ((K+1 : ℕ) : ℝ≥0∞) / (K : ℝ≥0∞) * rootPatchQ (blackRootRedSet K) :=
  measure_red_factor rootPatchQ successorRootBlob_rootPatchQ_map K hK

theorem actual_rootPatch_red_sector_mass (K i : ℕ) (hi : i ≤ K) :
    rootPatchMeasure (redSector K i) = rootPatchMeasure (redSector K 0) :=
  measure_red_sector_zero rootPatchMeasure successorRootBlob_rootPatch_map K i hi

theorem redDegreeSet_zero : redDegreeSet 0 = ∅ := by
  ext d
  simp only [redDegreeSet,mem_ofPred_eq,mem_empty_iff_false,iff_false,not_and]
  intro hK hred
  have := blackPorts_pos d.1
  omega

end WP.V5.Brownian.BC.RedSlots
