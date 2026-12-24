import Papers.WP.Proof.RandomGeometry.V5BCNative.CyclicBoundaryOrder.All

/-! Exact finite-address pullback of the SAME actual AdjacentSides/Paired.
The graph is not supplied by a decoder or an assumed compatibility field. -/
noncomputable section
namespace WP.V5.Brownian.BC.CyclicReroot
open WP.V5.Brownian.BC.Geometry Common VertexRoot

def nodeRootIndex : (s : Shape) → NodeIndex s :=
  BinaryTree.rec () (fun _ _ _ _ _ => Sum.inl ())

@[simp] theorem nodeRoot_address (s : Shape) : nodeAddress s (nodeRootIndex s) = [] := by
  cases s <;> rfl

theorem nodeAddress_eq_nil_iff (s : Shape) (i : NodeIndex s) : nodeAddress s i = [] ↔ i=nodeRootIndex s := by
  constructor
  · intro h
    exact (nodeAddress_injective s) (h.trans (nodeRoot_address s).symm)
  · intro h
    rw [h,nodeRoot_address]

def indexedDirected (s : Shape) (v : VertexIndex s) (j : Fin 3) (w : VertexIndex s) (k : Fin 3) : Prop :=
  k=0 ∧ ∃ p : List Bool, vertexAddress s w = some p ∧
    ((p=[] ∧ vertexAddress s v=none ∧ j=0) ∨
      ∃ q : List Bool, ∃ b : Bool, p=q++[b] ∧ vertexAddress s v=some q ∧ j=(if b then 2 else 1))

def indexedPaired (s : Shape) (v : VertexIndex s) (j : Fin 3) (w : VertexIndex s) (k : Fin 3) : Prop :=
  indexedDirected s v j w k ∨ indexedDirected s w k v j

theorem actual_vertexIndex_val (t : FiniteTree) (v : VertexIndex t.1) :
    (vertexIndexEquiv t v).val = vertexAddress t.1 v := by
  cases v <;> rfl

theorem actual_AdjacentSides_indexed (t : FiniteTree) (v : VertexIndex t.1) (j : Fin 3)
    (w : VertexIndex t.1) (k : Fin 3) :
    AdjacentSides (.inl t) (vertexIndexEquiv t v) j (vertexIndexEquiv t w) k ↔
      indexedDirected t.1 v j w k := by
  simp only [AdjacentSides,indexedDirected,actual_vertexIndex_val]

theorem actual_Paired_indexed (t : FiniteTree) (v : VertexIndex t.1) (j : Fin 3)
    (w : VertexIndex t.1) (k : Fin 3) :
    Paired (.inl t) (vertexIndexEquiv t v) j (vertexIndexEquiv t w) k ↔
      indexedPaired t.1 v j w k :=
  or_congr (actual_AdjacentSides_indexed t v j w k) (actual_AdjacentSides_indexed t w k v j)

def nodeDirected (s : Shape) (v : NodeIndex s) (j : Fin 3) (w : NodeIndex s) (k : Fin 3) : Prop :=
  k=0 ∧ ∃ b : Bool, nodeAddress s w = nodeAddress s v ++ [b] ∧ j=(if b then 2 else 1)

def nodePaired (s : Shape) (v : NodeIndex s) (j : Fin 3) (w : NodeIndex s) (k : Fin 3) : Prop :=
  nodeDirected s v j w k ∨ nodeDirected s w k v j

theorem indexedDirected_to_incoming (s : Shape) (v : VertexIndex s) (j : Fin 3) (u : Unit) (k : Fin 3) :
    ¬ indexedDirected s v j (Sum.inl u) k := by
  simp [indexedDirected,vertexAddress]

theorem indexedDirected_incoming (s : Shape) (u : Unit) (j : Fin 3) (w : NodeIndex s) (k : Fin 3) :
    indexedDirected s (Sum.inl u) j (Sum.inr w) k ↔ j=0 ∧ k=0 ∧ w=nodeRootIndex s := by
  simp [indexedDirected,vertexAddress,nodeAddress_eq_nil_iff,and_assoc,and_left_comm,and_comm]

theorem indexedDirected_nodes (s : Shape) (v : NodeIndex s) (j : Fin 3) (w : NodeIndex s) (k : Fin 3) :
    indexedDirected s (Sum.inr v) j (Sum.inr w) k ↔ nodeDirected s v j w k := by
  constructor
  · rintro ⟨hk,p,hp,hd⟩
    rcases hd with ⟨_,hn,_⟩ | ⟨q,b,hq,hv,hj⟩
    · cases hn
    · have hp' : nodeAddress s w = p := Option.some.inj hp
      have hv' : nodeAddress s v = q := Option.some.inj hv
      refine ⟨hk,b,?_,hj⟩
      exact hp'.trans (hq.trans (congrArg (fun q : List Bool => q++[b]) hv'.symm))
  · rintro ⟨hk,b,hb,hj⟩
    exact ⟨hk,nodeAddress s w,rfl,Or.inr ⟨nodeAddress s v,b,hb,rfl,hj⟩⟩

end WP.V5.Brownian.BC.CyclicReroot
