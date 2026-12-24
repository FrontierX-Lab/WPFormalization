import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteForestRootedRigidity
import Papers.WP.Proof.RandomGeometry.V5BCNative.ComponentPorts.UniquePair

/-! Once the literal sewn edge is fixed, the two separately rooted
halves are uniquely determined by the original angle and incidence
diagram. This is the inverse needed for the finite forest chart count. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.Brownian.BC.FiniteForestCoding

open Common VertexRoot CyclicReroot ActualParentTree ComponentPorts
open WP.V5.Brownian.BC.Geometry

private def NodeNeighbour (s : Shape) (u v : NodeIndex s) : Prop :=
  ∃ j k, nodePaired s u j v k

private theorem nodeNeighbours_connected (s : Shape) (v : NodeIndex s) :
    Relation.EqvGen (NodeNeighbour s) (nodeRootIndex s) v := by
  have hRec : ∀ n : ℕ, ∀ v : NodeIndex s, (nodeAddress s v).length = n →
      Relation.EqvGen (NodeNeighbour s) (nodeRootIndex s) v := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro w hW
      cases hP : parentIndex s w with
      | inl u =>
        cases u
        have hw := (parentIndex_incoming_iff s w).mp hP
        subst w
        exact .refl _
      | inr p =>
        have h := parent_indexedDirected s w
        rw [hP] at h
        have hd := (indexedDirected_nodes s p _ w 0).mp h
        have hn : NodeNeighbour s p w := ⟨_,0,Or.inl hd⟩
        obtain ⟨_,b,hAddress,_⟩ := hd
        have hLt : (nodeAddress s p).length < n := by simp [← hW,hAddress]
        exact .trans _ _ _ (ih _ hLt p rfl) (.rel _ _ hn)
  exact hRec _ v rfl

/-- The literal nodes of a finite half belong to the same adjacency
component after excluding the artificial incoming leaf. -/
theorem nodePaired_path (s : Shape) (v w : NodeIndex s) :
    Relation.EqvGen (fun a b => ∃ j k, nodePaired s a j b k) v w :=
  .trans _ _ _ (.symm _ _ (nodeNeighbours_connected s v)) (nodeNeighbours_connected s w)

private theorem gluedPair_swap (s a : Shape) (v w : NodeIndex s ⊕ NodeIndex a) (j k : Fin 3) :
    gluedPaired a s ((Equiv.sumComm _ _) v) j ((Equiv.sumComm _ _) w) k ↔
      gluedPaired s a v j w k := by
  rcases v with v | v <;> rcases w with w | w <;> rfl

private theorem gluedOpposite_swap (s a : FiniteTree) (v : NodeIndex s.1 ⊕ NodeIndex a.1)
    (j : Fin 3) :
    gluedOpposite a.1 s.1 (a.2, s.2) ((Equiv.sumComm _ _) v) j =
      gluedOpposite s.1 a.1 (s.2, a.2) v j := by
  cases v <;> rfl

private theorem leftHalf_stays_left (s a s' a' : Shape)
    (E : NodeIndex s ⊕ NodeIndex a ≃ NodeIndex s' ⊕ NodeIndex a')
    (port : NodeIndex s ⊕ NodeIndex a → Equiv.Perm (Fin 3))
    (hL : E (.inl (nodeRootIndex s)) = .inl (nodeRootIndex s'))
    (hR : E (.inr (nodeRootIndex a)) = .inr (nodeRootIndex a'))
    (hPair : ∀ v w j k, gluedPaired s' a' (E v) (port v j) (E w) (port w k) ↔
      gluedPaired s a v j w k) (v : NodeIndex s) :
    ∃ w : NodeIndex s', E (.inl v) = .inl w := by
  let P (v : NodeIndex s) := ∃ w, E (.inl v) = .inl w
  have hEdge (v w : NodeIndex s) (hN : NodeNeighbour s v w) : P v → P w := by
    rintro ⟨u,hu⟩
    obtain ⟨j,k,h⟩ := hN
    have hp := (hPair (.inl v) (.inl w) j k).mpr h
    cases hw : E (.inl w) with
    | inl w' => exact ⟨w',hw⟩
    | inr w' =>
      rw [hu,hw] at hp
      obtain ⟨_,hTop,_,_⟩ := hp
      have hEq : E (.inl w) = E (.inr (nodeRootIndex a)) :=
        hw.trans ((congrArg Sum.inr hTop).trans hR.symm)
      cases E.injective hEq
  have hPath (v w : NodeIndex s) (h : Relation.EqvGen (NodeNeighbour s) v w) : P v ↔ P w := by
    induction h with
    | refl => rfl
    | rel v w h =>
      refine ⟨hEdge v w h,hEdge w v ?_⟩
      obtain ⟨j,k,h⟩ := h
      exact ⟨k,j,h.symm⟩
    | symm v w _ ih => exact ih.symm
    | trans v w u _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  exact (hPath _ _ (nodeNeighbours_connected s v)).mp ⟨_,hL⟩

private def swappedSplitVertex (s a s' a' : Shape)
    (E : NodeIndex s ⊕ NodeIndex a ≃ NodeIndex s' ⊕ NodeIndex a') :
    NodeIndex a ⊕ NodeIndex s ≃ NodeIndex a' ⊕ NodeIndex s' :=
  ((Equiv.sumComm _ _).trans E).trans (Equiv.sumComm _ _)

private theorem swappedSplitVertex_Paired (s a s' a' : Shape)
    (E : NodeIndex s ⊕ NodeIndex a ≃ NodeIndex s' ⊕ NodeIndex a')
    (port : NodeIndex s ⊕ NodeIndex a → Equiv.Perm (Fin 3))
    (hPair : ∀ v w j k, gluedPaired s' a' (E v) (port v j) (E w) (port w k) ↔
      gluedPaired s a v j w k)
    (v w : NodeIndex a ⊕ NodeIndex s) (j k : Fin 3) :
    gluedPaired a' s' (swappedSplitVertex s a s' a' E v) (port ((Equiv.sumComm _ _) v) j)
      (swappedSplitVertex s a s' a' E w) (port ((Equiv.sumComm _ _) w) k) ↔
      gluedPaired a s v j w k :=
  (gluedPair_swap s' a' _ _ _ _).trans ((hPair _ _ _ _).trans (by
    cases v <;> cases w <;> rfl))

private theorem cast_nodeIndex_of_address (s s' : FiniteTree) (h : s = s')
    (v : NodeIndex s.1) (w : NodeIndex s'.1)
    (hv : nodeAddress s'.1 w = nodeAddress s.1 v) :
    cast (congrArg (fun T : FiniteTree => NodeIndex T.1) h) v = w := by
  subst s'
  exact nodeAddress_injective s.1 hv.symm

private theorem leftHalf_rigid (s a s' a' : FiniteTree)
    (E : NodeIndex s.1 ⊕ NodeIndex a.1 ≃ NodeIndex s'.1 ⊕ NodeIndex a'.1)
    (port : NodeIndex s.1 ⊕ NodeIndex a.1 → Equiv.Perm (Fin 3))
    (hL : E (.inl (nodeRootIndex s.1)) = .inl (nodeRootIndex s'.1))
    (hR : E (.inr (nodeRootIndex a.1)) = .inr (nodeRootIndex a'.1))
    (hPortL : port (.inl (nodeRootIndex s.1)) 0 = 0)
    (hRot : ∀ v j, port v (j + 1) = port v j + 1)
    (hPair : ∀ v w j k, gluedPaired s'.1 a'.1 (E v) (port v j) (E w) (port w k) ↔
      gluedPaired s.1 a.1 v j w k)
    (hOpposite : ∀ v j, gluedOpposite s'.1 a'.1 (s'.2, a'.2) (E v) (port v j) =
      gluedOpposite s.1 a.1 (s.2, a.2) v j) :
    ∃ h : s = s', ∀ v, E (.inl v) =
      .inl (cast (congrArg (fun T : FiniteTree => NodeIndex T.1) h) v) := by
  classical
  have hLeft := leftHalf_stays_left s.1 a.1 s'.1 a'.1 E port hL hR hPair
  have hRight (v : NodeIndex a.1) : ∃ w, E (.inr v) = .inr w := by
    let Y := swappedSplitVertex s.1 a.1 s'.1 a'.1 E
    have hyL : Y (.inl (nodeRootIndex a.1)) = .inl (nodeRootIndex a'.1) :=
      congrArg (Equiv.sumComm _ _) hR
    have hyR : Y (.inr (nodeRootIndex s.1)) = .inr (nodeRootIndex s'.1) :=
      congrArg (Equiv.sumComm _ _) hL
    obtain ⟨w,hw⟩ := leftHalf_stays_left a.1 s.1 a'.1 s'.1 Y
      (fun v => port ((Equiv.sumComm _ _) v)) hyL hyR
      (swappedSplitVertex_Paired _ _ _ _ E port hPair) v
    exact ⟨w,(Equiv.sumComm _ _).injective hw⟩
  let f (v : NodeIndex s.1) := (hLeft v).choose
  have hf (v : NodeIndex s.1) : E (.inl v) = .inl (f v) := (hLeft v).choose_spec
  have hfInj : Function.Injective f := by
    intro v w h
    exact Sum.inl.inj (E.injective ((hf v).trans ((congrArg Sum.inl h).trans (hf w).symm)))
  have hfSurj : Function.Surjective f := by
    intro w
    obtain ⟨v,hv⟩ := E.surjective (.inl w)
    cases v with
    | inl v => exact ⟨v,Sum.inl.inj ((hf v).symm.trans hv)⟩
    | inr v =>
      obtain ⟨j,hj⟩ := hRight v
      rw [hj] at hv
      cases hv
  let F := Equiv.sumCongr (Equiv.refl Unit) (Equiv.ofBijective f ⟨hfInj,hfSurj⟩)
  let P (v : VertexIndex s.1) := Sum.elim (fun _ => Equiv.refl (Fin 3))
    (fun i => port (.inl i)) v
  have hfRoot : f (nodeRootIndex s.1) = nodeRootIndex s'.1 :=
    Sum.inl.inj ((hf (nodeRootIndex s.1)).symm.trans hL)
  have hFpair (v w : VertexIndex s.1) (j k : Fin 3) (h : indexedPaired s.1 v j w k) :
      indexedPaired s'.1 (F v) (P v j) (F w) (P w k) := by
    rcases v with u | v <;> rcases w with u' | w
    · exact (indexedPaired_incoming_incoming _ _ _ _ _ h).elim
    · obtain ⟨rfl,rfl,rfl⟩ := (indexedPaired_incoming _ _ _ _ _).mp h
      change indexedPaired s'.1 (.inl u) 0 (.inr (f (nodeRootIndex s.1)))
        (port (.inl (nodeRootIndex s.1)) 0)
      rw [hfRoot,hPortL]
      exact (indexedPaired_incoming _ _ _ _ _).mpr ⟨rfl,rfl,rfl⟩
    · obtain ⟨rfl,rfl,rfl⟩ := (indexedPaired_incoming _ _ _ _ _).mp h.symm
      change indexedPaired s'.1 (.inr (f (nodeRootIndex s.1)))
        (port (.inl (nodeRootIndex s.1)) 0) (.inl u') 0
      rw [hfRoot,hPortL]
      exact ((indexedPaired_incoming _ _ _ _ _).mpr ⟨rfl,rfl,rfl⟩).symm
    · have hS := (hPair (.inl v) (.inl w) j k).mpr ((indexedPaired_nodes _ _ _ _ _).mp h)
      rw [hf v,hf w] at hS
      exact (indexedPaired_nodes _ _ _ _ _).mpr hS
  have hFopp (v : VertexIndex s.1) (j : Fin 3) :
      vertexOpposite s'.1 s'.2 (F v) (P v j) = vertexOpposite s.1 s.2 v j := by
    cases v with
    | inl u => rfl
    | inr v =>
      have hh := hOpposite (.inl v) j
      rw [hf v] at hh
      exact hh
  have hFrot (v : VertexIndex s.1) (j : Fin 3) : P v (j + 1) = P v j + 1 := by
    cases v with
    | inl u => rfl
    | inr v => exact hRot (.inl v) j
  have hCode := finiteTree_eq_of_rooted_oriented_diagram s s' F P rfl hFrot hFpair hFopp
  refine ⟨hCode,fun v => (hf v).trans ?_⟩
  have hh := (rooted_oriented_diagram_address_port s.1 s'.1 F P rfl hFrot hFpair (.inr v)).1
  change some (nodeAddress s'.1 (f v)) = some (nodeAddress s.1 v) at hh
  exact congrArg Sum.inl (cast_nodeIndex_of_address s s' hCode v (f v) (Option.some.inj hh)).symm

/-- The original oriented diagram fixing the seam identifies each
physical node with the identical literal address in its original half. -/
theorem gluedHalves_identification_of_oriented_diagram (s a s' a' : FiniteTree)
    (E : NodeIndex s.1 ⊕ NodeIndex a.1 ≃ NodeIndex s'.1 ⊕ NodeIndex a'.1)
    (port : NodeIndex s.1 ⊕ NodeIndex a.1 → Equiv.Perm (Fin 3))
    (hL : E (.inl (nodeRootIndex s.1)) = .inl (nodeRootIndex s'.1))
    (hR : E (.inr (nodeRootIndex a.1)) = .inr (nodeRootIndex a'.1))
    (hPortL : port (.inl (nodeRootIndex s.1)) 0 = 0)
    (hPortR : port (.inr (nodeRootIndex a.1)) 0 = 0)
    (hRot : ∀ v j, port v (j + 1) = port v j + 1)
    (hPair : ∀ v w j k, gluedPaired s'.1 a'.1 (E v) (port v j) (E w) (port w k) ↔
      gluedPaired s.1 a.1 v j w k)
    (hOpposite : ∀ v j, gluedOpposite s'.1 a'.1 (s'.2, a'.2) (E v) (port v j) =
      gluedOpposite s.1 a.1 (s.2, a.2) v j) :
    ∃ (hs : s = s') (ha : a = a'),
      (∀ v, E (.inl v) = .inl (cast (congrArg (fun T : FiniteTree => NodeIndex T.1) hs) v)) ∧
      (∀ v, E (.inr v) = .inr (cast (congrArg (fun T : FiniteTree => NodeIndex T.1) ha) v)) := by
  obtain ⟨hs,hsNode⟩ := leftHalf_rigid s a s' a' E port hL hR hPortL hRot hPair hOpposite
  let F := swappedSplitVertex s.1 a.1 s'.1 a'.1 E
  obtain ⟨ha,haNode⟩ := leftHalf_rigid a s a' s' F (fun v => port ((Equiv.sumComm _ _) v))
    (congrArg (Equiv.sumComm _ _) hR) (congrArg (Equiv.sumComm _ _) hL)
    hPortR (fun v j => hRot _ j) (swappedSplitVertex_Paired _ _ _ _ E port hPair)
    (fun v j => by
      change gluedOpposite a'.1 s'.1 (a'.2, s'.2)
        ((Equiv.sumComm _ _) (E ((Equiv.sumComm _ _) v)))
        (port ((Equiv.sumComm _ _) v) j) = _
      rw [gluedOpposite_swap,← gluedOpposite_swap a s]
      exact hOpposite ((Equiv.sumComm _ _) v) j)
  refine ⟨hs,ha,hsNode,fun v => ?_⟩
  apply (Equiv.sumComm _ _).injective
  exact haNode v

/-- Fixing both real endpoints and ports of a sewn edge gives literal
equality of the two rooted half codes on either side. -/
theorem gluedHalves_eq_of_oriented_diagram (s a s' a' : FiniteTree)
    (E : NodeIndex s.1 ⊕ NodeIndex a.1 ≃ NodeIndex s'.1 ⊕ NodeIndex a'.1)
    (port : NodeIndex s.1 ⊕ NodeIndex a.1 → Equiv.Perm (Fin 3))
    (hL : E (.inl (nodeRootIndex s.1)) = .inl (nodeRootIndex s'.1))
    (hR : E (.inr (nodeRootIndex a.1)) = .inr (nodeRootIndex a'.1))
    (hPortL : port (.inl (nodeRootIndex s.1)) 0 = 0)
    (hPortR : port (.inr (nodeRootIndex a.1)) 0 = 0)
    (hRot : ∀ v j, port v (j + 1) = port v j + 1)
    (hPair : ∀ v w j k, gluedPaired s'.1 a'.1 (E v) (port v j) (E w) (port w k) ↔
      gluedPaired s.1 a.1 v j w k)
    (hOpposite : ∀ v j, gluedOpposite s'.1 a'.1 (s'.2, a'.2) (E v) (port v j) =
      gluedOpposite s.1 a.1 (s.2, a.2) v j) : s = s' ∧ a = a' := by
  obtain ⟨hs,ha,_,_⟩ := gluedHalves_identification_of_oriented_diagram s a s' a' E port
    hL hR hPortL hPortR hRot hPair hOpposite
  exact ⟨hs,ha⟩

end WP.V5.Brownian.BC.FiniteForestCoding
