import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteForestCutEndpointAngles
import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteAnySidePriorProposal.Representation

/-! The actual rooted binary code is determined by the oriented finite
incidence, chosen incoming leaf and angles. This identifies literal
angular coordinates after successive physical rerootings. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.Brownian.BC.FiniteForestCoding

open Common VertexRoot CyclicReroot ActualParentTree
open WP.V5.Brownian.BC.Geometry

private theorem port_eq_of_rotation (f : Equiv.Perm (Fin 3))
    (h : ∀ j, f (j + 1) = f j + 1) (h₀ : f 0 = 0) (j : Fin 3) : f j = j := by
  have h₁ : f 1 = 1 := by simpa [h₀] using h 0
  have h₂ : f 2 = 2 := by simpa [h₁] using h 1
  fin_cases j <;> assumption

private theorem paired_directed_of_source (s : Shape) (v w : VertexIndex s) (j k : Fin 3)
    (h : indexedPaired s v j w k) (hV : vertexAddress s v = none ∨ j ≠ 0) :
    indexedDirected s v j w k := by
  rcases h with h | h
  · exact h
  · rcases hV with hV | hV
    · obtain ⟨_,a,ha,_⟩ := h
      rw [hV] at ha
      cases ha
    · exact (hV h.1).elim

private theorem indexedDirected_vertexAddress (s t : Shape)
    (a b : VertexIndex s) (a' b' : VertexIndex t) (j : Fin 3) (k k' : Fin 3)
    (h : indexedDirected s a j b k) (h' : indexedDirected t a' j b' k')
    (ha : vertexAddress t a' = vertexAddress s a) :
    vertexAddress t b' = vertexAddress s b := by
  obtain ⟨_,p,hp,⟨hrp,ha₀,_⟩ | ⟨u,d,hpu,hau,hj⟩⟩ := h
  · have ha' : vertexAddress t a' = none := ha.trans ha₀
    obtain ⟨_,q,hq,⟨hQ,_,_⟩ | ⟨u,d,_,hu,_⟩⟩ := h'
    · rw [hp,hq,hrp,hQ]
    · rw [ha'] at hu
      cases hu
  · have ha' := ha.trans hau
    obtain ⟨_,q,hq,⟨_,hA,_⟩ | ⟨v,e,hqv,hav,he⟩⟩ := h'
    · rw [ha'] at hA
      cases hA
    · have huv := Option.some.inj (ha'.symm.trans hav)
      have hde : d = e := by
        have hPort := hj.symm.trans he
        cases d <;> cases e <;> simp at hPort ⊢
      rw [hp,hq,hpu,hqv,huv,hde]

theorem rooted_oriented_diagram_address_port (s t : Shape) (E : VertexIndex s ≃ VertexIndex t)
    (port : VertexIndex s → Equiv.Perm (Fin 3))
    (hRoot : E (.inl ()) = .inl ()) (hRot : ∀ v j, port v (j + 1) = port v j + 1)
    (hPair : ∀ v w j k, indexedPaired s v j w k →
      indexedPaired t (E v) (port v j) (E w) (port w k)) :
    ∀ v, vertexAddress t (E v) = vertexAddress s v ∧ port v 0 = 0 := by
  have hRootPort : port (.inl ()) 0 = 0 := by
    have hp := hPair _ _ _ _ (Or.inl (parent_indexedDirected s (nodeRootIndex s)))
    rw [parentIndex_root,parentPort_root,hRoot] at hp
    rcases hp with hp | hp
    · obtain ⟨_,p,_,⟨_,_,h⟩ | ⟨q,d,hq,hA,h⟩⟩ := hp
      · exact h
      · cases hA
    · obtain ⟨_,p,hp,_⟩ := hp
      cases hp
  have hNode : ∀ n : ℕ, ∀ i : NodeIndex s, (nodeAddress s i).length = n →
      vertexAddress t (E (.inr i)) = vertexAddress s (.inr i) ∧ port (.inr i) 0 = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro i hLen
      let p := parentIndex s i
      let j := parentPort s i
      have ho : indexedDirected s p j (.inr i) 0 := parent_indexedDirected s i
      have hParent : vertexAddress t (E p) = vertexAddress s p ∧ port p 0 = 0 := by
        cases hP : p with
        | inl u =>
          cases u
          exact ⟨by rw [hRoot]; rfl,hRootPort⟩
        | inr a =>
          rw [hP] at ho
          obtain ⟨_,b,hAddress,_⟩ := (indexedDirected_nodes s a j i 0).mp ho
          apply ih (nodeAddress s a).length (by simp [← hLen,hAddress]) a rfl
      have ht := hPair p (.inr i) j 0 (Or.inl ho)
      rw [port_eq_of_rotation (port p) (hRot p) hParent.2 j] at ht
      have hSource : vertexAddress t (E p) = none ∨ j ≠ 0 := by
        rw [hParent.1]
        obtain ⟨_,b,_,⟨_,hNone,_⟩ | ⟨a,d,_,_,hJ⟩⟩ := ho
        · exact Or.inl hNone
        · exact Or.inr (by rw [hJ]; cases d <;> decide)
      have hDirected := paired_directed_of_source t _ _ _ _ ht hSource
      exact ⟨indexedDirected_vertexAddress s t _ _ _ _ _ _ _ ho hDirected hParent.1,hDirected.1⟩
  rintro (u | i)
  · cases u
    exact ⟨by rw [hRoot]; rfl,hRootPort⟩
  · exact hNode _ i rfl

private theorem shape_eq_of_addresses (s t : Shape)
    (h : ∀ a, HasAddress s a ↔ HasAddress t a) : s = t := by
  induction s generalizing t with
  | nil =>
    cases t with
    | nil => rfl
    | node u l r =>
      cases u
      have hBad := (h [false]).mpr (by trivial)
      simp [HasAddress,shapeAfter,childShape] at hBad
  | node u l r hl hr =>
    cases u
    cases t with
    | nil =>
      have hBad := (h [false]).mp (by trivial)
      simp [HasAddress,shapeAfter,childShape] at hBad
    | node u l' r' =>
      cases u
      exact congrArg₂ (BinaryTree.node ()) (hl l' (fun a => h (false :: a)))
        (hr r' (fun a => h (true :: a)))

private theorem vertexAddress_injective (s : Shape) : Function.Injective (vertexAddress s) := by
  rintro (a | a) (b | b) h
  · cases a; cases b; rfl
  · cases h
  · cases h
  · exact congrArg Sum.inr (nodeAddress_injective s (Option.some.inj h))

private theorem coordinates_eq_of_nodeOpposite (s : Shape) (x y : Coordinates s)
    (h : ∀ v j, nodeOpposite s x v j = nodeOpposite s y v j) : x = y := by
  induction s with
  | nil => exact Subsingleton.elim _ _
  | node u l r hl hr =>
    cases u
    have h₁ : (firstAngles l r x).1 = (firstAngles l r y).1 := h (.inl ()) 1
    have h₂ : (firstAngles l r x).2 = (firstAngles l r y).2 := h (.inl ()) 2
    apply (WP.V5.BC.splitBranch l r).injective
    rw [WP.V5.BC.splitBranch_apply,WP.V5.BC.splitBranch_apply]
    exact Prod.ext (Prod.ext h₁ h₂) (Prod.ext
      (hl _ _ (fun v j => h (.inr (.inl v)) j)) (hr _ _ (fun v j => h (.inr (.inr v)) j)))

/-- Two codes with the same rooted oriented diagram and the same actual
opposite angle at each paired port have identical shape and coordinates. -/
theorem finiteTree_eq_of_rooted_oriented_diagram (s t : FiniteTree)
    (E : VertexIndex s.1 ≃ VertexIndex t.1) (port : VertexIndex s.1 → Equiv.Perm (Fin 3))
    (hRoot : E (.inl ()) = .inl ()) (hRot : ∀ v j, port v (j + 1) = port v j + 1)
    (hPair : ∀ v w j k, indexedPaired s.1 v j w k →
      indexedPaired t.1 (E v) (port v j) (E w) (port w k))
    (hOpposite : ∀ v j, vertexOpposite t.1 t.2 (E v) (port v j) = vertexOpposite s.1 s.2 v j) :
    s = t := by
  obtain ⟨s,x⟩ := s
  obtain ⟨t,y⟩ := t
  have h := rooted_oriented_diagram_address_port s t E port hRoot hRot hPair
  have hDomain (a : List Bool) : HasAddress s a ↔ HasAddress t a := by
    constructor
    · intro ha
      obtain ⟨i,hi⟩ := nodeAddress_surjective s a ha
      have hE := (h (.inr i)).1
      cases hZ : E (.inr i) with
      | inl z => simp [hZ,vertexAddress,hi] at hE
      | inr j =>
        rw [hZ] at hE
        have haddr : nodeAddress t j = a := (Option.some.inj hE).trans hi
        rw [← haddr]
        exact nodeAddress_valid t j
    · intro ha
      obtain ⟨i,hi⟩ := nodeAddress_surjective t a ha
      obtain ⟨v,hv⟩ := E.surjective (.inr i)
      have hE := (h v).1
      rw [hv] at hE
      cases v with
      | inl z => cases hE
      | inr j =>
        have haddr : nodeAddress s j = a := (Option.some.inj hE).symm.trans hi
        rw [← haddr]
        exact nodeAddress_valid s j
  have hShape := shape_eq_of_addresses s t hDomain
  subst t
  have hId (v : VertexIndex s) : E v = v := vertexAddress_injective s (h v).1
  have hSame : y = x := coordinates_eq_of_nodeOpposite s y x (fun v j => by
    have ho := hOpposite (.inr v) j
    rw [hId (.inr v),port_eq_of_rotation _ (hRot (.inr v)) (h (.inr v)).2 j] at ho
    exact ho)
  subst y
  rfl

open FiniteUniformRootMark FiniteAnySidePriorProposal

theorem finiteMarkedCode_eq_of_same_data (q q' : MarkedCode)
    (hT : forgetMark q = forgetMark q')
    (hV : (finiteMarkedVertex q).val = (finiteMarkedVertex q').val)
    (hJ : finiteMarkedPort q = finiteMarkedPort q')
    (hPoint : q.2.2.2.2 = q'.2.2.2.2) : q = q' := by
  rcases q with ⟨s,x,i,j,z⟩
  rcases q' with ⟨s',x',i',j',z'⟩
  have hS : s = s' := congrArg Sigma.fst hT
  subst s'
  have hx : x = x' := eq_of_heq (Sigma.mk.inj hT).2
  subst x'
  have hI : i = i' := (indexEquiv ⟨s,x⟩).injective (Subtype.ext hV)
  subst i'
  have hJ' : j = j' := Fin.ext (congrArg (fun k : Fin 3 => k.val) hJ)
  subst j'
  change z = z' at hPoint
  subst z'
  rfl

/-- With the actual incoming leaf fixed, preserving the marked vertex,
corner and triangle coordinate gives literal equality of marked codes. -/
theorem finiteMarkedCode_eq_of_rooted_oriented_diagram (q q' : MarkedCode)
    (E : VertexIndex q.1 ≃ VertexIndex q'.1) (port : VertexIndex q.1 → Equiv.Perm (Fin 3))
    (hRoot : E (.inl ()) = .inl ()) (hRot : ∀ v j, port v (j + 1) = port v j + 1)
    (hPair : ∀ v w j k, indexedPaired q.1 v j w k →
      indexedPaired q'.1 (E v) (port v j) (E w) (port w k))
    (hOpposite : ∀ v j, vertexOpposite q'.1 q'.2.1 (E v) (port v j) =
      vertexOpposite q.1 q.2.1 v j)
    (hMarker : E (vertexPartitionEquiv q.1 q.2.2.1) = vertexPartitionEquiv q'.1 q'.2.2.1)
    (hCorner : port (vertexPartitionEquiv q.1 q.2.2.1) (finiteMarkedPort q) =
      finiteMarkedPort q')
    (hPoint : q.2.2.2.2 = q'.2.2.2.2) : q = q' := by
  apply finiteMarkedCode_eq_of_same_data q q'
      (finiteTree_eq_of_rooted_oriented_diagram (forgetMark q) (forgetMark q') E port
        hRoot hRot hPair hOpposite) _ _ hPoint
  · change (vertexIndexEquiv (forgetMark q) (vertexPartitionEquiv q.1 q.2.2.1)).val =
      (vertexIndexEquiv (forgetMark q') (vertexPartitionEquiv q'.1 q'.2.2.1)).val
    rw [actual_vertexIndex_val,actual_vertexIndex_val,← hMarker]
    exact ((rooted_oriented_diagram_address_port q.1 q'.1 E port hRoot hRot hPair _).1).symm
  · have h := (rooted_oriented_diagram_address_port q.1 q'.1 E port hRoot hRot hPair
      (vertexPartitionEquiv q.1 q.2.2.1)).2
    rw [port_eq_of_rotation _ (hRot _) h] at hCorner
    exact hCorner

end WP.V5.Brownian.BC.FiniteForestCoding
