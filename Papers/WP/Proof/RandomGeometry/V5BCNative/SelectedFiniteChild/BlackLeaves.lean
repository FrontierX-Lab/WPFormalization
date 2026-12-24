import Papers.WP.Proof.RandomGeometry.V5BCNative.SelectedFiniteChild.RootCubic

/-! An incoming red root has precisely all downward leaves as black ports,
including the one-leaf singleton. There is no incoming artificial child. -/
noncomputable section
open _root_.Classical
namespace WP.V5.Brownian.BC.SelectedFiniteChild
open Common VertexRoot CyclicReroot P0RootProposal
open WP.V5.Brownian.BC.Geometry

def redBlackPort (p : PatchShape) (hp : RootPortRed p) (j : LeafNodeIndex p.shape) : BlackPort p :=
  ⟨Sum.inr j,by rw [hp];simp⟩

def redBlackLeafEquiv (p : PatchShape) (hp : RootPortRed p) : LeafNodeIndex p.shape ≃ BlackPort p where
  toFun := redBlackPort p hp
  invFun j := match he : j.val with
    | Sum.inl _ => False.elim (j.property (by rw [he,hp]))
    | Sum.inr i => i
  left_inv j := rfl
  right_inv j := by
    apply Subtype.ext
    rcases j with ⟨j,hj⟩
    cases j with
    | inl j => exact (hj hp).elim
    | inr j => rfl

theorem redBlackPort_address (d : RootInfiniteSeed) (hp : RootPortRed d.1)
    (j : LeafNodeIndex d.1.shape) :
    (patchStub d (redBlackPort d.1 hp j)).val=
      some (nodeAddress d.1.shape (embedLeafNode d.1.shape j)) := by
  unfold patchStub
  rw [vertexPartition_leaf,actual_vertexIndex_val]
  rfl

def finiteReplacement (d : RootInfiniteSeed) (V : AngleTree) (j : BlackPort d.1) : AngleTree :=
  if hj : j=d.2.2.1 then V else
    decode (d.2.2.2.1 ⟨j,hj⟩).1 (d.2.2.2.1 ⟨j,hj⟩).2

/-- Root-forest mass excludes the selected child and includes the actual red
leaf. This is not prefixMass, even when a prefix records the whole root. -/
def finiteRootMass (d : RootInfiniteSeed) : ℕ :=
  redBit d.1+∑ j : OtherBlackPort d.1 d.2.2.1,(d.2.2.2.1 j).1.numLeaves

theorem finiteReplacement_leafsum (d : RootInfiniteSeed) (V : AngleTree) :
    ∑ j : BlackPort d.1,(finiteReplacement d V j).numLeaves=
      V.numLeaves+∑ j : OtherBlackPort d.1 d.2.2.1,(d.2.2.2.1 j).1.numLeaves := by
  have he := Fintype.sum_subtype_add_sum_subtype
    (fun j : BlackPort d.1 => j=d.2.2.1) (fun j => (finiteReplacement d V j).numLeaves)
  rw [←he]
  apply congrArg₂ (·+·)
  · calc
      _=∑ _j : {j : BlackPort d.1 // j=d.2.2.1},V.numLeaves := by
        apply Finset.sum_congr (by ext; simp)
        intro j _hj
        rw [finiteReplacement,dite_eq_left j.property]
      _=V.numLeaves := by simp
  · apply Finset.sum_congr (by ext; simp)
    intro j _hj
    rw [finiteReplacement,dite_eq_right j.property]
    rw [FirstCut.native_decode_legacy,WP.V5.BC.decode_numLeaves]


end WP.V5.Brownian.BC.SelectedFiniteChild
