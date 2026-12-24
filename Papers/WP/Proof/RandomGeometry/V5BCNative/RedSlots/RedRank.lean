import Papers.WP.Proof.RandomGeometry.V5BCNative.CyclicStrict.All

/-! The rank of the actual optional red leaf in the existing literal planar
boundary order. Sector events refer to the same root-blob seed, not a scalar
replacement law. -/
noncomputable section
open MeasureTheory Set
namespace WP.V5.Brownian.BC.RedSlots
open WP.V5.Brownian.BC.Geometry Common VertexRoot CyclicReroot

def redRank (p : PatchShape) : ℕ :=
  (leafOrder p.shape (p.redLeaf.getD (Sum.inl ()))).val

theorem redBit_one_iff (p : PatchShape) : redBit p = 1 ↔ ∃ r, p.redLeaf = some r := by
  cases hr : p.redLeaf <;> simp [redBit,hr]

theorem red_blackPorts_eq_numLeaves (p : PatchShape) (hred : redBit p = 1) :
    blackPorts p = p.shape.numLeaves := by
  have h := blackPorts_redBit p
  rw [hred,VertexRoot.totalDegree,leafIndex_card] at h
  omega

theorem redRank_le_blackPorts (p : PatchShape) (hred : redBit p = 1) : redRank p ≤ blackPorts p := by
  rw [red_blackPorts_eq_numLeaves p hred]
  exact Nat.le_of_lt_succ (leafOrder p.shape (p.redLeaf.getD (Sum.inl ()))).isLt

theorem redRank_eq_zero_iff (p : PatchShape) (hred : redBit p = 1) :
    redRank p = 0 ↔ RootPortRed p := by
  obtain ⟨r,hr⟩ := (redBit_one_iff p).mp hred
  simp only [redRank,hr,Option.getD_some]
  constructor
  · intro h
    have he : leafOrder p.shape r = leafOrder p.shape (Sum.inl ()) := by
      apply Fin.ext
      exact h.trans (leafOrder_incoming p.shape).symm
    have hri := (leafOrder p.shape).injective he
    exact hr.trans (congrArg some hri)
  · intro h
    have hri : r = Sum.inl () := Option.some.inj (hr.symm.trans h)
    rw [hri]
    exact leafOrder_incoming p.shape

theorem successor_redRank (p : PatchShape) (r : LeafIndex p.shape) (hr : p.redLeaf = some r) :
    redRank (successorPatch p) =
      ((finRotate (p.shape.numLeaves+1)).symm (leafOrder p.shape r)).val := by
  simp only [redRank,successorPatch,hr,Option.map_some,Option.getD_some]
  exact successorLeafOrdered_rank p.shape r

theorem inverseRotate_val_eq_iff (n i : ℕ) (j : Fin (n+1)) (hi : i < n) :
    ((finRotate (n+1)).symm j).val = i ↔ j.val = i+1 := by
  let ii : Fin (n+1) := ⟨i,by omega⟩
  have hrot : (finRotate (n+1) ii).val = i+1 :=
    congrArg Fin.val (finRotate_of_lt hi)
  constructor
  · intro h
    have he : (finRotate (n+1)).symm j = ii := Fin.ext h
    have hj : j = finRotate (n+1) ii := by
      simpa only [Equiv.apply_symm_apply] using congrArg (finRotate (n+1)) he
    exact (congrArg Fin.val hj).trans hrot
  · intro h
    have he : j = finRotate (n+1) ii := Fin.ext (h.trans hrot.symm)
    rw [he,Equiv.symm_apply_apply]

def redSector (K i : ℕ) : Set RootBlobSeed :=
  {d | blackPorts d.1=K ∧ redBit d.1=1 ∧ redRank d.1=i}

theorem measurableSet_shapeEvent (P : PatchShape → Prop) :
    MeasurableSet {d : RootBlobSeed | P d.1} := by
  apply measurableSet_setOfPred.mpr
  apply WP.V5.BC.measurable_sigma_sections
  intro p
  change Measurable (fun _ : Coordinates p.shape => P p)
  exact measurable_const

theorem measurableSet_redSector (K i : ℕ) : MeasurableSet (redSector K i) :=
  measurableSet_shapeEvent (fun p => blackPorts p=K ∧ redBit p=1 ∧ redRank p=i)

theorem successor_redSector_preimage (K i : ℕ) (hi : i < K) :
    successorRootBlob ⁻¹' redSector K i = redSector K (i+1) := by
  ext d
  have hfix (hK : blackPorts d.1=K) (hred : redBit d.1=1) :
      redRank (successorPatch d.1)=i ↔ redRank d.1=i+1 := by
    obtain ⟨r,hr⟩ := (redBit_one_iff d.1).mp hred
    have hN := (red_blackPorts_eq_numLeaves d.1 hred).symm.trans hK
    rw [successor_redRank d.1 r hr]
    have hh := inverseRotate_val_eq_iff d.1.shape.numLeaves i (leafOrder d.1.shape r) (by omega)
    simpa only [redRank,hr,Option.getD_some] using hh
  simp only [mem_preimage,redSector,mem_ofPred_eq,successorRootBlob,
    successorPatch_blackPorts,successorPatch_redBit]
  constructor <;> rintro ⟨hK,hred,hrank⟩
  · exact ⟨hK,hred,(hfix hK hred).mp hrank⟩
  · exact ⟨hK,hred,(hfix hK hred).mpr hrank⟩

end WP.V5.Brownian.BC.RedSlots
