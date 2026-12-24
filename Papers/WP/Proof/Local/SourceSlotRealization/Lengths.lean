import Papers.WP.Proof.Local.SourceSlotRealization.Recovery

/-! Exact original slot lengths and one twist/Jacobian factor per true edge.
Loops retain two carrier slots while using one physical edge variable. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Classical BigOperators
namespace WP.V5.SourceSlotRealization
open Set WP.External WP.Critical WP.V5.Local
variable {k n : ℕ} (p : SlotPattern k)
  (a : Fin (Fintype.card (Vertex p))→ℕ) (sigma : Fin n→Fin (Fintype.card (Vertex p)))
local notation "D" => CutSkeleton.cutData (skeleton p) a sigma
local notation "L" => labData p a sigma

/-- The reconstructed complete half-side labelling gives the ORIGINAL
slot-length function, including equality of the two slots of each loop. -/
theorem source_slot_length (x : Fin (Fintype.card p.Edge)→ℝ) (i : Fin k) :
    p.slotLengths (fun e=>x (edgeLab p e)) i=x (CutSlot.edgeOf D (root p) L i) := by
  unfold SlotPattern.slotLengths
  split_ifs with hp
  · let s : Pair p:=⟨hp.choose,hp.choose_spec.1⟩
    have hi : i∈s.val:=hp.choose_spec.2
    have he : CutSlot.edgeOf D (root p) L i=edgeLab p (Sum.inl s) := by
      apply (CutSlot.mem_pairFiber D (root p) L _ i).mp
      rw [pairFiber_original]
      exact hi
    rw [he]
  · have hi : i∈p.externalSlots := by
      simp only [SlotPattern.externalSlots,Finset.mem_sdiff,Finset.mem_univ,true_and]
      intro hx
      obtain ⟨s,hs,his⟩:=Finset.mem_biUnion.mp hx
      exact hp ⟨s,hs,his⟩
    have he : CutSlot.edgeOf D (root p) L i=edgeLab p (Sum.inr ⟨i,hi⟩) :=
      congrArg Prod.fst (labData_external p a sigma ⟨i,hi⟩)
    rw [he]

/-- Every true source edge occurs once in the twist product. -/
theorem source_twist_jacobian (x : Fin (Fintype.card p.Edge)→ℝ) :
    p.twistJacobian (fun e=>x (edgeLab p e))=∏ e:Fin (Fintype.card p.Edge),x e :=
  Equiv.prod_comp (edgeLab p) x

/-- Nonnegative edge lengths are bounded by the whole ORIGINAL labelled
carrier perimeter, with each paired side retained in that perimeter. -/
theorem source_edge_le_slot_sum (x : Fin (Fintype.card p.Edge)→ℝ) (hx : ∀e,0≤x e)
    (e : Fin (Fintype.card p.Edge)) :
    x e≤∑ i:Fin k,p.slotLengths (fun f=>x (edgeLab p f)) i := by
  obtain ⟨b,hb⟩:=skeleton_star p e
  let i:=(lab p).symm ⟨(e,b),hb⟩
  have he : CutSlot.edgeOf (skeleton p).emptyCuspData (root p) (lab p) i=e := by
    exact congrArg (fun q:CutSlot.CarrierSide (skeleton p).emptyCuspData (root p)=>q.val.1)
      ((lab p).apply_symm_apply ⟨(e,b),hb⟩)
  have hslot (j : Fin k) : p.slotLengths (fun f=>x (edgeLab p f)) j=
      x (CutSlot.edgeOf (skeleton p).emptyCuspData (root p) (lab p) j) :=
    source_slot_length p (fun _=>0) Fin.elim0 x j
  calc
    x e=p.slotLengths (fun f=>x (edgeLab p f)) i := by rw [hslot,he]
    _ ≤ ∑ j:Fin k,p.slotLengths (fun f=>x (edgeLab p f)) j :=
      Finset.single_le_sum (fun j _=>by rw [hslot];exact hx _) (Finset.mem_univ i)

end WP.V5.SourceSlotRealization
