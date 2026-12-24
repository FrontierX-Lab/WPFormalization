import Papers.WP.Proof.RandomGeometry.V5BCNative.RawBlobDomain.RawCell

/-! Literal ordinary black-cut-root BC angular coefficients. The red leaf,
when present, is a nonroot leaf; arbitrary-side red roots are excluded. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace WP.V5.Brownian.BC.CyclicReroot
open WP.V5.Brownian.BC.Geometry Common VertexRoot

open Classical in
def rawBlobCoefficient (ε K : ℕ) : ℝ≥0∞ :=
  ∑' p : PatchShape, if blackPorts p=K ∧ redBit p=ε ∧ ¬RootPortRed p
    then rawBlobAngularVolume p else 0

open Classical in
theorem rawBlobCoefficient_eq_native (ε K : ℕ) :
    rawBlobCoefficient ε K = ∑' p : PatchShape,
      if blackPorts p=K ∧ redBit p=ε ∧ ¬RootPortRed p then patchAngularVolume p else 0 := by
  classical
  unfold rawBlobCoefficient
  apply tsum_congr
  intro p
  split_ifs <;> simp only [rawBlobAngularVolume_eq_actual]

theorem rawBlobCoefficient_zero_degree (ε : ℕ) : rawBlobCoefficient ε 0=0 := by
  classical
  unfold rawBlobCoefficient
  apply ENNReal.tsum_eq_zero.mpr
  intro p
  have hp : blackPorts p ≠ 0 := Nat.ne_of_gt (blackPorts_pos p)
  simp only [hp,false_and,↓reduceIte]

theorem rawBlobCoefficient_color_ge_two (ε K : ℕ) (hε : 2≤ε) : rawBlobCoefficient ε K=0 := by
  classical
  unfold rawBlobCoefficient
  apply ENNReal.tsum_eq_zero.mpr
  intro p
  have hp : redBit p ≠ ε := by have := redBit_le_one p; omega
  simp only [hp,and_false,false_and,↓reduceIte]

theorem cutRoot_size_dictionary (p : PatchShape) (K : ℕ) (hK : blackPorts p=K) :
    VertexRoot.totalDegree p=K+redBit p ∧
      p.shape.numLeaves+1=K+redBit p ∧
      p.shape.numNodes+2=K+redBit p := by
  have hd := blackPorts_redBit p
  have hl := leafIndex_card p.shape
  have hn := BinaryTree.numLeaves_eq_numNodes_succ p.shape
  change blackPorts p+redBit p=Nat.card (LeafIndex p.shape) at hd
  rw [hl,hK] at hd
  exact ⟨(blackPorts_redBit p).symm.trans (by rw [hK]),by omega,by omega⟩

theorem cutRoot_noRed_size (p : PatchShape) (K : ℕ) (hK : blackPorts p=K) (h0 : redBit p=0) :
    VertexRoot.totalDegree p=K ∧ p.shape.numLeaves=K-1 ∧ p.shape.numNodes=K-2 := by
  have h := cutRoot_size_dictionary p K hK
  rw [h0] at h
  omega

theorem cutRoot_oneRed_size (p : PatchShape) (K : ℕ) (hK : blackPorts p=K) (h1 : redBit p=1) :
    VertexRoot.totalDegree p=K+1 ∧ p.shape.numLeaves=K ∧ p.shape.numNodes=K-1 := by
  have h := cutRoot_size_dictionary p K hK
  rw [h1] at h
  omega

end WP.V5.Brownian.BC.CyclicReroot
