import Papers.WP.Proof.RandomGeometry.V5BCNative.OrdinaryOffspring.Coefficients
import Papers.WP.Proof.RandomGeometry.V5BCNative.VertexRoot.BlobNilCells

/-! The literal zero-offspring angular coefficient is the unit-volume
trivial red blob rooted on the other side. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open MeasureTheory Set
open scoped ENNReal

namespace WP.V5.Brownian.BC.OrdinaryOffspring

open Common VertexRoot CyclicReroot
open WP.V5.Brownian.BC.Geometry

private def trivialBlackRootRed : PatchShape := ⟨.nil, some (Sum.inr ())⟩

private theorem blackRootRed_degree_one_iff (p : PatchShape) :
    (blackPorts p = 1 ∧ redBit p = 1 ∧ ¬RootPortRed p) ↔ p = trivialBlackRootRed := by
  constructor
  · rintro ⟨hdegree, hred, hroot⟩
    have hnodes : p.shape.numNodes = 0 := by
      simpa using (cutRoot_oneRed_size p 1 hdegree hred).2.2
    rcases p with ⟨s, r⟩
    cases s with
    | nil =>
      cases r with
      | none => simp [redBit] at hred
      | some i =>
        rcases i with u | u <;> cases u
        · exact (hroot rfl).elim
        · rfl
    | node a l r =>
      simp [BinaryTree.numNodes] at hnodes
  · rintro rfl
    refine ⟨?_, rfl, ?_⟩
    · have h := blackPorts_redBit trivialBlackRootRed
      have htotal : VertexRoot.totalDegree trivialBlackRootRed = 2 := by
        rw [VertexRoot.totalDegree, leafIndex_card]
        rfl
      rw [htotal, show redBit trivialBlackRootRed = 1 from rfl] at h
      omega
    · simp [trivialBlackRootRed, RootPortRed]

private theorem noRedBlob_degree_one_zero : rawBlobCoefficient 0 1 = 0 := by
  classical
  rw [rawBlobCoefficient_eq_native]
  apply ENNReal.tsum_eq_zero.mpr
  intro p
  split_ifs with hp
  · have h := (cutRoot_noRed_size p 1 hp.1 hp.2.1).1
    have hs := totalDegree_ge_two p
    omega
  · rfl

private theorem blackRootRed_degree_one_coefficient : rawBlobCoefficient 1 1 = 1 := by
  classical
  rw [rawBlobCoefficient_eq_native, tsum_eq_single trivialBlackRootRed]
  · rw [ite_eq_left ((blackRootRed_degree_one_iff _).mpr rfl)]
    exact trivial_red_blob_volume (Sum.inr ())
  · intro p hp
    rw [ite_eq_right (fun h => hp ((blackRootRed_degree_one_iff p).mp h))]

/-- The genuine zero-offspring sector has the unit-volume red-blob coefficient. -/
theorem original_zero_offspring_weight :
    rawOffspringWeight 0 = ENNReal.ofReal xiCrit * ENNReal.ofReal (ordinaryQ ^ (-1 : ℤ)) := by
  norm_num [rawOffspringWeight, noRedBlob_degree_one_zero, blackRootRed_degree_one_coefficient]

end WP.V5.Brownian.BC.OrdinaryOffspring
