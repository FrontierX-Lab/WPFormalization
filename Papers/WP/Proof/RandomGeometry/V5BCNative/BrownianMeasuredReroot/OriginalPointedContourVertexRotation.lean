import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPointedContourRotationTransitions
import Mathlib.Data.Finset.Sort
import Mathlib.Logic.Equiv.Fin.Rotate

/-! A finite dart rotation assembled from the canonical contour targets.
The original opposite-corner involution supplies the order of tree
corners. Each such block starts with its own outgoing dart and then its
incoming reverse darts in increasing cyclic rank. At the added vertex the
minimum corners are ordered by their original ranks. -/

set_option autoImplicit false

namespace WP.V5.Brownian.MeasuredReroot.FiniteLabelledContour

universe u v

variable {V : Type u} {n : ℕ} (c : FiniteLabelledContour V n)

private def moveBlockHead {I : Type v} (turn : Equiv.Perm I) (extra : I → ℕ)
    (x : Σ i, Fin (extra i + 1)) : Σ i, Fin (extra i + 1) :=
  if x.2.val = 0 then ⟨turn x.1, 0⟩ else x

private theorem moveBlockHead_zero {I : Type v} (turn : Equiv.Perm I) (extra : I → ℕ) (i : I) :
    moveBlockHead turn extra ⟨i, 0⟩ = ⟨turn i, 0⟩ := rfl

private theorem moveBlockHead_nonzero {I : Type v} (turn : Equiv.Perm I) (extra : I → ℕ)
    (i : I) (j : Fin (extra i + 1)) (h : j.val ≠ 0) :
    moveBlockHead turn extra ⟨i, j⟩ = ⟨i, j⟩ :=
  ite_eq_right h

private def rotateBlockHeads {I : Type v} (turn : Equiv.Perm I) (extra : I → ℕ) :
    Equiv.Perm (Σ i, Fin (extra i + 1)) where
  toFun := moveBlockHead turn extra
  invFun := moveBlockHead turn.symm extra
  left_inv := by
    rintro ⟨i, j⟩
    by_cases h : j.val = 0
    · have hz : j = 0 := Fin.ext h
      subst j
      rw [moveBlockHead_zero, moveBlockHead_zero, Equiv.symm_apply_apply]
    · rw [moveBlockHead_nonzero _ _ _ _ h, moveBlockHead_nonzero _ _ _ _ h]
  right_inv := by
    rintro ⟨i, j⟩
    by_cases h : j.val = 0
    · have hz : j = 0 := Fin.ext h
      subst j
      rw [moveBlockHead_zero, moveBlockHead_zero, Equiv.apply_symm_apply]
    · rw [moveBlockHead_nonzero _ _ _ _ h, moveBlockHead_nonzero _ _ _ _ h]

/-- Rotate inside a nonempty block. After its last index continue at
the head of the next block. Empty incoming lists still retain the head. -/
def blockRotation {I : Type v} (turn : Equiv.Perm I) (extra : I → ℕ) :
    Equiv.Perm (Σ i, Fin (extra i + 1)) :=
  (Equiv.sigmaCongrRight (fun i => finRotate (extra i + 1))).trans (rotateBlockHeads turn extra)

theorem blockRotation_apply_inner {I : Type v} (turn : Equiv.Perm I) (extra : I → ℕ)
    (i : I) (j : Fin (extra i + 1)) (h : j.val < extra i) :
    blockRotation turn extra ⟨i, j⟩ =
      ⟨i, ⟨j.val + 1, Nat.succ_lt_succ h⟩⟩ := by
  change rotateBlockHeads turn extra ⟨i, finRotate (extra i + 1) j⟩ = _
  rw [show finRotate (extra i + 1) j = ⟨j.val + 1, Nat.succ_lt_succ h⟩ from finRotate_of_lt h]
  exact moveBlockHead_nonzero turn extra i ⟨j.val + 1, Nat.succ_lt_succ h⟩ (Nat.succ_ne_zero j.val)

theorem blockRotation_apply_last {I : Type v} (turn : Equiv.Perm I) (extra : I → ℕ) (i : I) :
    blockRotation turn extra ⟨i, Fin.last (extra i)⟩ = ⟨turn i, 0⟩ := by
  change rotateBlockHeads turn extra ⟨i, finRotate (extra i + 1) (Fin.last (extra i))⟩ = _
  rw [finRotate_last]
  exact moveBlockHead_zero turn extra i

theorem incomingRank_injective (a : Fin n) : Function.Injective (incomingRank a) := by
  intro s t he
  have h (i : Fin n) : (i.val : ℤ) = (incomingRank a i + (a.val : ℤ)) % (n : ℤ) := by
    unfold incomingRank
    rw [Int.emod_add_emod, sub_add_cancel]
    have hi := i.isLt
    exact (Int.emod_eq_of_lt (by omega) (by omega)).symm
  apply Fin.ext
  apply Int.ofNat_inj.mp
  rw [h s, h t, he]

private noncomputable def incomingRanks (i : Fin n) : Finset ℤ := by
  classical
  exact (Finset.univ.filter (fun j => c.target j = some i)).image (incomingRank i)

private noncomputable def incomingRankEntry (i : Fin n) (j : {j : Fin n // c.target j = some i}) :
    c.incomingRanks i :=
  ⟨incomingRank i j.val, by
    classical
    exact Finset.mem_image.mpr ⟨j.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.property⟩, rfl⟩⟩

private noncomputable def incomingRanksEquiv (i : Fin n) :
    {j : Fin n // c.target j = some i} ≃ c.incomingRanks i := by
  classical
  refine Equiv.ofBijective (c.incomingRankEntry i) ⟨?_, ?_⟩
  · intro j k he
    exact Subtype.ext (incomingRank_injective i (congrArg Subtype.val he))
  · rintro ⟨a, ha⟩
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ha
    exact ⟨⟨j, (Finset.mem_filter.mp hj).2⟩, rfl⟩

/-- Number of incoming darts whose target is this exact original corner. -/
noncomputable def incomingCount (i : Fin n) : ℕ := (c.incomingRanks i).card

/-- Position of an incoming dart in the increasing order of its rank. -/
noncomputable def incomingIndex (i : Fin n) :
    {j : Fin n // c.target j = some i} ≃ Fin (c.incomingCount i) :=
  (c.incomingRanksEquiv i).trans ((c.incomingRanks i).orderIsoOfFin rfl).symm.toEquiv

theorem incomingIndex_lt_iff (i : Fin n) (j k : {j : Fin n // c.target j = some i}) :
    c.incomingIndex i j < c.incomingIndex i k ↔ incomingRank i j.val < incomingRank i k.val := by
  change ((c.incomingRanks i).orderIsoOfFin rfl).symm (c.incomingRankEntry i j) <
    ((c.incomingRanks i).orderIsoOfFin rfl).symm (c.incomingRankEntry i k) ↔ _
  exact ((c.incomingRanks i).orderIsoOfFin rfl).symm.lt_iff_lt

private def unitSumFinEquiv (m : ℕ) : Unit ⊕ Fin m ≃ Fin (m + 1) where
  toFun := Sum.elim (fun _ => 0) Fin.succ
  invFun := Fin.cases (Sum.inl ()) Sum.inr
  left_inv := by rintro (⟨⟩ | i) <;> rfl
  right_inv := by
    intro i
    exact Fin.cases rfl (fun _ => rfl) i

/-- The outgoing dart sits at index zero. The incoming block follows
in increasing order of exact unrolled rank reduced to this turn. -/
noncomputable def cornerBlockIndex (i : Fin n) :
    c.CornerDartBlock i ≃ Fin (c.incomingCount i + 1) :=
  (Equiv.sumCongr (Equiv.refl Unit) (c.incomingIndex i)).trans (unitSumFinEquiv _)

@[simp] theorem cornerBlockIndex_outgoing (i : Fin n) :
    c.cornerBlockIndex i (.inl ()) = 0 := rfl

@[simp] theorem cornerBlockIndex_incoming (i : Fin n) (j : {j : Fin n // c.target j = some i}) :
    c.cornerBlockIndex i (.inr j) = (c.incomingIndex i j).succ := rfl

private noncomputable def minimumCorners : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun i => c.label (c.vertex i) = c.contour.minimum)

private noncomputable def minimumCornersEquiv :
    c.minimumCorners ≃ {i : Fin n // c.label (c.vertex i) = c.contour.minimum} where
  toFun i := ⟨i.val, by
    classical
    exact (Finset.mem_filter.mp i.property).2⟩
  invFun i := ⟨i.val, by
    classical
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.property⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Index the distinguished vertex by the increasing actual contour
ranks of the minimum corners. -/
noncomputable def distinguishedIndex :
    Fin c.minimumCorners.card ≃ c.IncidentDart none :=
  (c.minimumCorners.orderIsoOfFin rfl).toEquiv.trans
    (c.minimumCornersEquiv.trans c.distinguishedDartEquiv)

noncomputable def distinguishedRotation : Equiv.Perm (c.IncidentDart none) :=
  c.distinguishedIndex.symm.trans ((finRotate _).trans c.distinguishedIndex)

/-- The opposite dart of an original tree edge is a fixed-point-free
involution of its contour positions. At the opposite position the start
vertex is the original edge's end vertex. -/
structure OppositeCornerPairing where
  flip : Equiv.Perm (Fin n)
  involutive : Function.Involutive flip
  flip_ne_self : ∀ i, flip i ≠ i
  start_at_reverse : ∀ i, c.vertex (flip i) = c.vertex (c.wrap (i.val + 1))

theorem OppositeCornerPairing.end_at_reverse (pairing : c.OppositeCornerPairing) (i : Fin n) :
    c.vertex (c.wrap ((pairing.flip i).val + 1)) = c.vertex i := by
  rw [← pairing.start_at_reverse, pairing.involutive i]

theorem finRotate_eq_wrap_succ (i : Fin n) : finRotate n i = c.wrap (i.val + 1) := by
  let _ : NeZero n := i.neZero
  apply Fin.ext
  have h := congrArg Fin.val (finRotate_apply i)
  change (finRotate n i).val = (i.val + 1) % n
  rw [h, Fin.add_def]
  change (i.val + (1 : Fin n).val) % n = (i.val + 1) % n
  rw [Fin.val_one' n, Nat.add_mod_mod]

theorem finRotate_wrap (i : ℕ) : finRotate n (c.wrap i) = c.wrap (i + 1) := by
  rw [c.finRotate_eq_wrap_succ]
  exact Fin.ext (Nat.mod_add_mod i n 1)

/-- The tree corner order used in each real vertex is the inverse
of taking the opposite corner and then advancing on the contour. -/
def OppositeCornerPairing.cornerTurn (pairing : c.OppositeCornerPairing) : Equiv.Perm (Fin n) :=
  (finRotate n).symm.trans pairing.flip

theorem OppositeCornerPairing.cornerTurn_vertex (pairing : c.OppositeCornerPairing) (i : Fin n) :
    c.vertex (pairing.cornerTurn c i) = c.vertex i := by
  unfold OppositeCornerPairing.cornerTurn
  rw [Equiv.trans_apply, pairing.start_at_reverse, ← c.finRotate_eq_wrap_succ,
    Equiv.apply_symm_apply]

theorem OppositeCornerPairing.cornerTurn_at_contour_end (pairing : c.OppositeCornerPairing) (i : ℕ) :
    pairing.cornerTurn c (c.wrap (i + 1)) = pairing.flip (c.wrap i) := by
  rw [← c.finRotate_wrap i]
  rw [OppositeCornerPairing.cornerTurn, Equiv.trans_apply, Equiv.symm_apply_apply]

def OppositeCornerPairing.turnAtVertex (pairing : c.OppositeCornerPairing) (v : V) :
    Equiv.Perm {i : Fin n // c.vertex i = v} where
  toFun i := ⟨pairing.cornerTurn c i.val, by rw [pairing.cornerTurn_vertex c, i.property]⟩
  invFun i := ⟨(pairing.cornerTurn c).symm i.val, by
    have h := pairing.cornerTurn_vertex c ((pairing.cornerTurn c).symm i.val)
    rw [Equiv.apply_symm_apply, i.property] at h
    exact h.symm⟩
  left_inv i := Subtype.ext ((pairing.cornerTurn c).symm_apply_apply i.val)
  right_inv i := Subtype.ext ((pairing.cornerTurn c).apply_symm_apply i.val)

noncomputable def realVertexIndices (v : V) :
    c.IncidentDart (some v) ≃
      Σ i : {i : Fin n // c.vertex i = v}, Fin (c.incomingCount i.val + 1) :=
  (c.incidentDartCornerBlockEquiv v).symm.trans
    (Equiv.sigmaCongrRight (fun i => c.cornerBlockIndex i.val))

theorem realVertexIndices_apply_block (v : V) (i : {i : Fin n // c.vertex i = v})
    (d : c.CornerDartBlock i.val) :
    c.realVertexIndices v (c.incidentDartCornerBlockEquiv v ⟨i, d⟩) =
      ⟨i, c.cornerBlockIndex i.val d⟩ := by
  simp only [realVertexIndices, Equiv.trans_apply, Equiv.symm_apply_apply]
  rfl

/-- The rotation within a vertex fiber. Its real blocks follow the
supplied cyclic order on the original corners. -/
noncomputable def rotateVertexFiber (pairing : c.OppositeCornerPairing) :
    (v : Option V) → Equiv.Perm (c.IncidentDart v)
  | none => c.distinguishedRotation
  | some v =>
      (c.realVertexIndices v).trans
        ((blockRotation (pairing.turnAtVertex c v) (fun i => c.incomingCount i.val)).trans
          (c.realVertexIndices v).symm)

theorem rotateVertexFiber_realIndices (pairing : c.OppositeCornerPairing) (v : V)
    (d : c.IncidentDart (some v)) :
    c.realVertexIndices v (c.rotateVertexFiber pairing (some v) d) =
      blockRotation (pairing.turnAtVertex c v) (fun i => c.incomingCount i.val)
        (c.realVertexIndices v d) := by
  simp only [rotateVertexFiber, Equiv.trans_apply, Equiv.apply_symm_apply]

/-- Global vertex rotation retains the original source vertex of each
dart while moving to the next dart in its specified order. -/
noncomputable def vertexRotation (pairing : c.OppositeCornerPairing) : Equiv.Perm (Dart n) :=
  c.dartFiberPartition.symm.trans
    ((Equiv.sigmaCongrRight (c.rotateVertexFiber pairing)).trans c.dartFiberPartition)

theorem vertexRotation_apply_of_fiber (pairing : c.OppositeCornerPairing) {v : Option V}
    (d : c.IncidentDart v) :
    c.vertexRotation pairing d.val = (c.rotateVertexFiber pairing v d).val := by
  rcases d with ⟨d, hd⟩
  cases hd
  rfl

theorem vertexRotation_preserves_vertex (pairing : c.OppositeCornerPairing) (d : Dart n) :
    c.dartVertex (c.vertexRotation pairing d) = c.dartVertex d :=
  ((c.rotateVertexFiber pairing (c.dartVertex d)) ⟨d, rfl⟩).property

/-- The face permutation first reverses the traversed edge and then
advances in the rotation at the other endpoint. -/
noncomputable def facePermutation (pairing : c.OppositeCornerPairing) : Equiv.Perm (Dart n) :=
  dartFlip.trans (c.vertexRotation pairing)

theorem facePermutation_moves_to_endpoint (pairing : c.OppositeCornerPairing) (d : Dart n) :
    c.dartVertex (c.facePermutation pairing d) = c.dartVertex (dartFlip d) :=
  c.vertexRotation_preserves_vertex pairing (dartFlip d)

end WP.V5.Brownian.MeasuredReroot.FiniteLabelledContour
