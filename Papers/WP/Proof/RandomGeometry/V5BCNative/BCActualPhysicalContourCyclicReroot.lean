import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualPhysicalContourIndexedTurn
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualPhysicalCyclicWalk
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualPhysicalContourArcParity
import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteForestGraftedCarrier

/-! The original angular reroot reads the same finite contour from the
corner of the actual newly incoming leaf. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.Brownian.BC

open Common VertexRoot CyclicReroot FiniteForestCoding WP.V5.Brownian.BC.Geometry
open ComponentPorts

/-- The literal new finite chart obtained by walking the specified number
of physical leaf successors in the original angular tree. -/
def physicalLeafReroot (t : FiniteTree) (k : ℕ) : FiniteTree :=
  ⟨afterLeafSuccessors t.1 k, afterLeafSuccessorsCoordinates t.1 k t.2⟩

private theorem physicalLeafReroot_succ (t : FiniteTree) (k : ℕ) :
    physicalLeafReroot t (k+1) = successorFiniteTree (physicalLeafReroot t k) := rfl

/-- Joining the incoming folded edge to the empty half is the first
true leaf successor. The upper splice therefore keeps exactly the
old visits and advances by one additional original leaf rank. -/
theorem physicalLeafReroot_swing_empty (t : FiniteTree) (k : ℕ) :
    physicalLeafReroot (swingFiniteTree t finiteEmptyTree) k = physicalLeafReroot t (k + 1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [physicalLeafReroot_succ, physicalLeafReroot_succ, ih]

theorem physicalLeafReroot_duration (t : FiniteTree) (k : ℕ) :
    (finiteContourEdgeVisits t).length =
      (finiteContourEdgeVisits (physicalLeafReroot t k)).length := by
  rw [finiteContourEdgeVisits_length,finiteContourEdgeVisits_length]
  change _ = 4 * (afterLeafSuccessors t.1 k).numLeaves - 2
  rw [afterLeafSuccessors_numLeaves]

/-- The exact original visit index in the chart before moving the root. -/
def physicalLeafRerootOldRank (t : FiniteTree) (k : ℕ) (r : PhysicalContourRank t)
    (i : PhysicalContourRank (physicalLeafReroot t k)) : PhysicalContourRank t :=
  ⟨(r.val + i.val) % (finiteContourEdgeVisits t).length, Nat.mod_lt _ r.isLt.bot_lt⟩

private def rerootContourDart (s : Shape) (k : ℕ) (p : VertexIndex s × Fin 3) :
    VertexIndex (afterLeafSuccessors s k) × Fin 3 :=
  (afterLeafSuccessorsVertices s k p.1,afterLeafSuccessorsPorts s k p.1 p.2)

private theorem contourDartAtIncoming (t : FiniteTree)
    (h : 0 < (finiteContourEdgeVisits t).length) :
    (physicalContourIndexedDart t ⟨0,h⟩).1 = .inl () ∧
      (physicalContourIndexedDart t ⟨0,h⟩).2 = 0 := by
  have he := (contourEdgeVisits_head_last (decode t.1 t.2)).1
  change (finiteContourEdgeVisits t).head? = some ([],true) at he
  rw [List.head?_eq_getElem?,List.getElem?_eq_getElem h] at he
  have hp : physicalContourVisit t ⟨0,h⟩ = ([],true) := Option.some.inj he
  have hStart : physicalContourStartVertex t ⟨0,h⟩ = rootVertex (.inl t) := by
    apply Subtype.ext
    change contourVisitStart (physicalContourVisit t ⟨0,h⟩) = none
    rw [hp]
    rfl
  have hRoot : (vertexIndexEquiv t).symm (rootVertex (.inl t)) = .inl () :=
    (vertexIndexEquiv t).symm_apply_apply (.inl ())
  refine ⟨(congrArg (vertexIndexEquiv t).symm hStart).trans hRoot, ?_⟩
  rw [physicalContourIndexedDart, hp]
  rfl

private theorem incomingIndexedPort_zero {s : Shape} {j : Fin 3}
    (h : hasIndexedContourPort s (.inl ()) j) : j = 0 := by
  obtain ⟨v,k,hv⟩ := h
  cases v with
  | inl v => exact (indexedPaired_incoming_incoming _ _ _ _ _ hv).elim
  | inr v => exact ((indexedPaired_incoming _ _ _ _ _).mp hv).1

/-- Genuine angular rerooting rotates the original physical directed
edge list to the corresponding original leaf departure. -/
theorem physicalLeafReroot_contourDart (t : FiniteTree) (k : ℕ) (r : PhysicalContourRank t)
    (hr : afterLeafSuccessorsVertices t.1 k (physicalContourIndexedDart t r).1 = .inl ())
    (i : PhysicalContourRank (physicalLeafReroot t k)) :
    let D := (finiteContourEdgeVisits t).length
    let j : PhysicalContourRank t := ⟨(r.val + i.val) % D,Nat.mod_lt _ r.isLt.bot_lt⟩
    rerootContourDart t.1 k (physicalContourIndexedDart t j) =
      physicalContourIndexedDart (physicalLeafReroot t k) i := by
  intro D j
  let T := physicalLeafReroot t k
  let L := (finiteContourEdgeVisits T).length
  have hLen : D = L := physicalLeafReroot_duration t k
  have hD : 0 < L := hLen ▸ r.isLt.bot_lt
  let A (a : Fin L) := rerootContourDart t.1 k (physicalContourIndexedDart t (Fin.cast hLen.symm a))
  let B := physicalContourIndexedDart T
  let r' := Fin.cast hLen r
  have hA (a : Fin L) : indexedContourTurn T.1 (A a)
      (A ⟨(a.val + 1) % L,Nat.mod_lt _ hD⟩) := by
    let b := Fin.cast hLen.symm a
    have hNext : physicalContourNext t b =
        Fin.cast hLen.symm ⟨(a.val + 1) % L,Nat.mod_lt _ hD⟩ := by
      apply Fin.ext
      change (a.val + 1) % D = (a.val + 1) % L
      rw [hLen]
    have hTurn := physicalContourIndexedTurn_next t b
    rw [hNext] at hTurn
    exact (afterLeafSuccessors_indexedContourTurn t.1 k _ _).mpr hTurn
  have hB (a : Fin L) : indexedContourTurn T.1 (B a)
      (B ⟨(a.val + 1) % L,Nat.mod_lt _ hD⟩) := physicalContourIndexedTurn_next T a
  have hRoot₁ : (A r').1 = .inl () := by
    have hCast : Fin.cast hLen.symm r' = r := Fin.ext rfl
    simp only [A,hCast,rerootContourDart,hr]
  have hRoot₂ : (A r').2 = 0 := by
    have hPort : hasIndexedContourPort T.1 (A r').1 (A r').2 :=
      (afterLeafSuccessors_hasIndexedContourPort t.1 k _ _).mpr
        (physicalContourIndexedDart_active t (Fin.cast hLen.symm r'))
    rw [hRoot₁] at hPort
    exact incomingIndexedPort_zero hPort
  obtain ⟨hv,hp⟩ := contourDartAtIncoming T hD
  have hRoot : A r' = B ⟨0,hD⟩ := Prod.ext (hRoot₁.trans hv.symm) (hRoot₂.trans hp.symm)
  have hWalk := indexedContourWalk_translate T.1 hD A B r' hA hB hRoot i
  have hJ : Fin.cast hLen.symm ⟨(r'.val + i.val) % L,Nat.mod_lt _ hD⟩ = j := by
    apply Fin.ext
    change (r.val + i.val) % L = (r.val + i.val) % D
    rw [hLen]
  change A ⟨(r'.val + i.val) % L,Nat.mod_lt _ hD⟩ = _ at hWalk
  simpa only [A,hJ] using hWalk

/-- The original opposite-visit involution is carried by the same
physical rank rotation. -/
theorem physicalLeafReroot_edgeFlip (t : FiniteTree) (k : ℕ) (r : PhysicalContourRank t)
    (hr : afterLeafSuccessorsVertices t.1 k (physicalContourIndexedDart t r).1 = .inl ())
    (i : PhysicalContourRank (physicalLeafReroot t k)) :
    physicalContourEdgeFlip t (physicalLeafRerootOldRank t k r i) =
      physicalLeafRerootOldRank t k r (physicalContourEdgeFlip (physicalLeafReroot t k) i) := by
  let T := physicalLeafReroot t k
  let R := physicalLeafRerootOldRank t k r
  let j := physicalContourEdgeFlip T i
  let D := physicalContourIndexedDart t
  have hSame (a : PhysicalContourRank T) :
      rerootContourDart t.1 k (D (R a)) = physicalContourIndexedDart T a :=
    physicalLeafReroot_contourDart t k r hr a
  have hOther : indexedPaired T.1 (physicalContourIndexedDart T i).1
      (physicalContourIndexedDart T i).2 (physicalContourIndexedDart T j).1
      (physicalContourIndexedDart T j).2 := physicalContourIndexedDart_pair_flip T i
  rw [← hSame i, ← hSame j] at hOther
  have hPair := (afterLeafSuccessors_indexedPaired t.1 k (D (R i)).1 (D (R j)).1
    (D (R i)).2 (D (R j)).2).mp hOther
  have hOld := physicalContourIndexedDart_pair_flip t (R i)
  obtain ⟨hV,hP⟩ := indexedPaired_unique t.1 _ _ _ _ _ _ hOld hPair
  exact physicalContourIndexedDart_injective t (Prod.ext hV hP)

/-- An initial segment in the new physical clock is exactly the old
directed arc between the same two physical corners. -/
theorem physicalLeafReroot_arc (t : FiniteTree) (k : ℕ) (r : PhysicalContourRank t)
    (i j : PhysicalContourRank (physicalLeafReroot t k)) :
    contourGridArc r.val (physicalLeafRerootOldRank t k r i).val
      (physicalLeafRerootOldRank t k r j).val ↔ j.val < i.val := by
  have h := physicalLeafReroot_duration t k
  exact contourGridArc_rotate_iff r.isLt (h.symm ▸ i.isLt) (h.symm ▸ j.isLt)

end WP.V5.Brownian.BC
