import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteForestRerootCoordinates
import Papers.WP.Proof.RandomGeometry.V5BCNative.ComponentPorts.UniquePair

/-! The corner walk uses the next active side at each actual vertex.
Its step is invariant under an original finite angular rerooting. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Brownian.BC
open Common VertexRoot CyclicReroot FiniteForestCoding
open ComponentPorts

/-- The sides that actually belong to an edge of the finite angular tree. -/
def hasIndexedContourPort (s : Shape) (v : VertexIndex s) (j : Fin 3) : Prop :=
  ∃ (w : VertexIndex s) (k : Fin 3), indexedPaired s v j w k

/-- The cyclic move on original sides. At a cubic vertex all three ports
are active. At a physical leaf the walk returns through the same side. -/
def nextIndexedContourPort (s : Shape) (v : VertexIndex s) (j : Fin 3) : Fin 3 :=
  open Classical in
  if hasIndexedContourPort s v (j + 1) then j + 1 else j

/-- Two successive original outgoing sides in the directed contour.
Cross the actual shared side, then take the cyclic turn at its endpoint. -/
def indexedContourTurn (s : Shape) (a b : VertexIndex s × Fin 3) : Prop :=
  ∃ k : Fin 3, indexedPaired s a.1 a.2 b.1 k ∧ b.2 = nextIndexedContourPort s b.1 k

theorem indexedContourTurn_unique {s : Shape} {a b c : VertexIndex s × Fin 3}
    (hb : indexedContourTurn s a b) (hc : indexedContourTurn s a c) : b = c := by
  obtain ⟨k, hk, hb⟩ := hb
  obtain ⟨l, hl, hc⟩ := hc
  obtain ⟨hv, hp⟩ := indexedPaired_unique s a.1 b.1 c.1 a.2 k l hk hl
  exact Prod.ext hv (hb.trans ((by rw [hv,hp] :
    nextIndexedContourPort s b.1 k = nextIndexedContourPort s c.1 l).trans hc.symm))

/-- Actual leaf rerooting transports every active side to an active
side, in both directions. -/
theorem afterLeafSuccessors_hasIndexedContourPort (s : Shape) (n : ℕ)
    (v : VertexIndex s) (j : Fin 3) :
    hasIndexedContourPort (afterLeafSuccessors s n) (afterLeafSuccessorsVertices s n v)
        (afterLeafSuccessorsPorts s n v j) ↔ hasIndexedContourPort s v j := by
  constructor
  · rintro ⟨w,k,hk⟩
    obtain ⟨a,rfl⟩ := (afterLeafSuccessorsVertices s n).surjective w
    obtain ⟨b,rfl⟩ := (afterLeafSuccessorsPorts s n a).surjective k
    exact ⟨a,b,(afterLeafSuccessors_indexedPaired s n v a j b).mp hk⟩
  · rintro ⟨w,k,hk⟩
    exact ⟨afterLeafSuccessorsVertices s n w, afterLeafSuccessorsPorts s n w k,
      (afterLeafSuccessors_indexedPaired s n v w j k).mpr hk⟩

theorem afterLeafSuccessors_nextIndexedContourPort (s : Shape) (n : ℕ)
    (v : VertexIndex s) (j : Fin 3) :
    nextIndexedContourPort (afterLeafSuccessors s n) (afterLeafSuccessorsVertices s n v)
        (afterLeafSuccessorsPorts s n v j) =
      afterLeafSuccessorsPorts s n v (nextIndexedContourPort s v j) := by
  classical
  have hAdd := afterLeafSuccessorsPorts_add_one s n v j
  have hPort := afterLeafSuccessors_hasIndexedContourPort s n v (j + 1)
  unfold nextIndexedContourPort
  rw [← hAdd, hPort]
  split_ifs <;> rfl

/-- The exact original cyclic turn is invariant under iterated true
angular rerooting, with both endpoints in their transported charts. -/
theorem afterLeafSuccessors_indexedContourTurn (s : Shape) (n : ℕ)
    (a b : VertexIndex s × Fin 3) :
    indexedContourTurn (afterLeafSuccessors s n)
        (afterLeafSuccessorsVertices s n a.1, afterLeafSuccessorsPorts s n a.1 a.2)
        (afterLeafSuccessorsVertices s n b.1, afterLeafSuccessorsPorts s n b.1 b.2) ↔
      indexedContourTurn s a b := by
  constructor
  · rintro ⟨k,hk,he⟩
    obtain ⟨j,rfl⟩ := (afterLeafSuccessorsPorts s n b.1).surjective k
    refine ⟨j,(afterLeafSuccessors_indexedPaired s n _ _ _ _).mp hk,?_⟩
    apply (afterLeafSuccessorsPorts s n b.1).injective
    exact he.trans (afterLeafSuccessors_nextIndexedContourPort s n b.1 j)
  · rintro ⟨j,hj,he⟩
    refine ⟨afterLeafSuccessorsPorts s n b.1 j,
      (afterLeafSuccessors_indexedPaired s n _ _ _ _).mpr hj,?_⟩
    exact (congrArg (afterLeafSuccessorsPorts s n b.1) he).trans
      (afterLeafSuccessors_nextIndexedContourPort s n b.1 j).symm

end WP.V5.Brownian.BC
