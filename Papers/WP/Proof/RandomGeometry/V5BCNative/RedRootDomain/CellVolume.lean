import Papers.WP.Proof.RandomGeometry.V5BCNative.RedRootDomain.AngularJacobian
import Papers.WP.Proof.RandomGeometry.V5BCNative.VertexRoot.BlobNilCells
import Papers.WP.Proof.RandomGeometry.V5BCNative.CellMeasurable.MeasurableCells

/-! The SAME actual red-rooted angular measure maps to the ordinary cell
with its computed Jacobian. In particular BC's red-blob coefficients have
exactly the native K nonroot leaves / K-1 cubic-node index convention. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace WP.V5.Brownian.BC.CyclicReroot
open WP.V5.Brownian.BC.Geometry Common VertexRoot

theorem redIncoming_cell_double_map (s : Shape) :
    (patchCellMeasure (redIncomingPatch s)).map (doubleCoordinates s) =
      (1/4 : ℝ≥0∞)^s.numNodes • cellMeasure 0 s := by
  have hs : {x : Coordinates s | BlobPatchCell (redIncomingPatch s) x} =
      doubleCoordinates s ⁻¹' {y | StrictAdmissible 0 s y} := by
    ext x
    exact redIncoming_blobCell_double_iff s x
  change ((angleVolume s).restrict {x | BlobPatchCell (redIncomingPatch s) x}).map (doubleCoordinates s) = _
  rw [hs,← Measure.restrict_map (measurable_doubleCoordinates s) (measurableSet_strictAdmissible s 0),
    doubleCoordinates_volume,Measure.restrict_smul,Common.Followup.cellMeasure_eq_strict]

theorem redIncoming_angularVolume (s : Shape) :
    patchAngularVolume (redIncomingPatch s) =
      (1/4 : ℝ≥0∞)^s.numNodes * cellMeasure 0 s univ := by
  have h := congrArg (fun μ : Measure (Coordinates s) => μ univ) (redIncoming_cell_double_map s)
  have hm := Measure.map_apply (μ := patchCellMeasure (redIncomingPatch s))
    (measurable_doubleCoordinates s) MeasurableSet.univ
  have hm' : (patchCellMeasure (redIncomingPatch s)).map (doubleCoordinates s) univ =
      patchAngularVolume (redIncomingPatch s) := hm.trans rfl
  exact hm'.symm.trans (h.trans rfl)

def redIncomingCoefficient (K : ℕ) : ℝ≥0∞ :=
  ∑' s : Shape, if s.numLeaves=K then patchAngularVolume (redIncomingPatch s) else 0

theorem redIncomingCoefficient_eq (K : ℕ) :
    redIncomingCoefficient K = (1/4 : ℝ≥0∞)^(K-1)*treeCoefficient K 0 := by
  rw [redIncomingCoefficient,treeCoefficient,← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro s
  by_cases hK : s.numLeaves=K
  · have hn : s.numNodes=K-1 := by
      have h := BinaryTree.numLeaves_eq_numNodes_succ s
      omega
    simp only [hK,↓reduceIte,redIncoming_angularVolume,hn]
  · simp only [hK,↓reduceIte,mul_zero]

theorem redIncomingCoefficient_zero : redIncomingCoefficient 0=0 := by
  rw [redIncomingCoefficient_eq,← Common.legacy_treeCoefficient,WP.V5.BC.treeCoefficient_zero,mul_zero]

theorem redIncomingCoefficient_one : redIncomingCoefficient 1=1 := by
  unfold redIncomingCoefficient
  rw [tsum_eq_single (.nil : Shape)]
  · simp only [BinaryTree.numLeaves,↓reduceIte]
    exact trivial_red_blob_volume (Sum.inl ())
  · intro s hs
    cases s with
    | nil => exact (hs rfl).elim
    | node u l r =>
      have hl := l.numLeaves_pos
      have hr := r.numLeaves_pos
      have hn : (BinaryTree.node u l r).numLeaves ≠ 1 := by
        simp only [BinaryTree.numLeaves]
        omega
      simp only [hn,↓reduceIte]

end WP.V5.Brownian.BC.CyclicReroot
