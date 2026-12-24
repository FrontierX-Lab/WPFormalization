import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryMarkedCoefficients
import Papers.WP.Proof.RandomGeometry.V5BCNative.RedRootDomain.CellVolume
import Papers.WP.Proof.RandomGeometry.V5BCNative.P0AuthorRebase.RawReindex

/-! The red coordinate in the actual marked offspring weights is a literal
cyclic reindexing of the red-incoming angle-zero coefficients. -/

noncomputable section
set_option autoImplicit false

open MeasureTheory Set
open scoped ENNReal

namespace WP.V5.Brownian.BC.OrdinaryOffspring

open Common VertexRoot CyclicReroot RedSlots P0AuthorRebase
open WP.V5.Brownian.BC.Geometry

/-- The rank-zero sector is the actual red-incoming angle-zero cell. Its
whole mass retains the critical angular weight with the signed exponent. -/
theorem rootPatchMeasure_redSector_zero_eq_redIncoming (K : ℕ) :
    rootPatchMeasure (redSector K 0) =
      ENNReal.ofReal (xiCrit * ordinaryQ ^ ((K : ℤ) - 2)) * redIncomingCoefficient K := by
  classical
  have hEvent (p : PatchShape) :
      (blackPorts p = K ∧ redBit p = 1 ∧ redRank p = 0) ↔
        RootPortRed p ∧ p.shape.numLeaves = K := by
    constructor
    · rintro ⟨hK, hRed, hRank⟩
      exact ⟨(redRank_eq_zero_iff p hRed).mp hRank,
        (red_blackPorts_eq_numLeaves p hRed).symm.trans hK⟩
    · rintro ⟨hRoot, hK⟩
      have hRed : redBit p = 1 := (redBit_one_iff p).mpr ⟨Sum.inl (), hRoot⟩
      exact ⟨(red_blackPorts_eq_numLeaves p hRed).trans hK, hRed,
        (redRank_eq_zero_iff p hRed).mpr hRoot⟩
  rw [redSector, rootPatchMeasure_shapeEvent (fun p =>
    blackPorts p = K ∧ redBit p = 1 ∧ redRank p = 0)]
  simp_rw [hEvent]
  let f (p : PatchShape) := if p.shape.numLeaves = K then patchWeight p * patchAngularVolume p
    else 0
  have hSub : (∑' p : PatchShape, if RootPortRed p ∧ p.shape.numLeaves = K then
      patchWeight p * patchAngularVolume p else 0) = ∑' p : {p // RootPortRed p}, f p.1 := by
    trans ∑' p : PatchShape, ({p : PatchShape | RootPortRed p}).indicator f p
    swap
    · exact (tsum_subtype {p : PatchShape | RootPortRed p} f).symm
    apply tsum_congr
    intro p
    by_cases hRoot : RootPortRed p <;> simp [f, hRoot]
  rw [hSub, ← redPatchEquiv.tsum_eq, redIncomingCoefficient, ← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro s
  change f (redPatch s) = _
  by_cases hK : s.numLeaves = K
  · have hW : patchWeight (redPatch s) = ENNReal.ofReal (xiCrit * ordinaryQ ^ ((K : ℤ) - 2)) := by
      rw [patchWeight, redPatch_redBit, redPatch_blackPorts, hK, pow_one]
    change f (redPatch s) = ENNReal.ofReal (xiCrit * ordinaryQ ^ ((K : ℤ) - 2)) *
      (if s.numLeaves = K then patchAngularVolume (redPatch s) else 0)
    change (if s.numLeaves = K then patchWeight (redPatch s) * patchAngularVolume (redPatch s)
      else 0) = _
    rw [ite_eq_left hK, hW, ite_eq_left hK]
  · simp [f, redPatch, hK]

/-- The true marked offspring atom at `(k,1)` is the sum of the `k+1`
actual cyclic sectors of the same angle-zero red-incoming patch. -/
theorem ordinaryMarkedOffspringWeight_red_eq_redIncoming (k : ℕ) :
    ordinaryMarkedOffspringWeight (k, 1) =
      ((k + 1 : ℕ) : ℝ≥0∞) *
        (ENNReal.ofReal (xiCrit * ordinaryQ ^ (((k + 1 : ℕ) : ℤ) - 2)) *
          ((1 / 4 : ℝ≥0∞) ^ k * treeCoefficient (k + 1) 0)) := by
  rw [ordinaryMarkedOffspringWeight_eq_color_coefficient,
    ← rootPatchMeasure_colorDegreeSet 1 (k + 1)]
  change rootPatchMeasure (blackRootRedSet (k + 1)) = _
  rw [measure_black_root_red rootPatchMeasure successorRootBlob_rootPatch_map,
    rootPatchMeasure_redSector_zero_eq_redIncoming, redIncomingCoefficient_eq, Nat.add_sub_cancel]

end WP.V5.Brownian.BC.OrdinaryOffspring
