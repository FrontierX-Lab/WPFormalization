import Papers.WP.Proof.Local.CutSlot.MirzakhaniCut

/-! Exact multiplicities of the COMPLETE side catalogue of one actual cut
component. Parallel projected geodesics never identify their formal sides. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Stage1.ActualRecording
open WP.External WP.V5.Local WP.V5.Local.CutSlot
open scoped BigOperators
variable {n r k : ℕ} (D : MulticurveCutData n r) (c : Fin D.components)
  (lab : Fin k ≃ CarrierSide D c)

/-- A nonself edge incident to the carrier has exactly one carrier slot. -/
theorem external_edge_fiber_singleton
    (hStar : ∀ e : Fin r, ∃ b : Fin 2, D.edgeVertex (e,b)=c)
    (e : Fin r) (he : e ∉ selfEdges D c) :
    ∃ i : Fin k, pairFiber D c lab e = {i} ∧ oppositeVertex D c lab i ≠ c := by
  obtain ⟨b,hb⟩ := hStar e
  let i := lab.symm ⟨(e,b),hb⟩
  have hi : edgeOf D c lab i=e := by simp only [i,edgeOf,Equiv.apply_symm_apply]
  have hnot : oppositeVertex D c lab i ≠ c := by
    intro h
    exact he (hi ▸ (self_edge_iff D c lab i).mpr h)
  refine ⟨i,?_,hnot⟩
  ext j
  rw [mem_pairFiber,Finset.mem_singleton]
  constructor
  · intro hj
    apply lab.injective
    exact carrierSide_unique D c (lab j) (lab i) (hj.trans hi.symm)
      (by
        intro h
        exact he (hj ▸ (self_edge_iff D c lab j).mpr h))
  · rintro rfl
    exact hi

/-- Each actual edge has two carrier slots precisely when it is self-glued,
and one otherwise. No side multiplicity is an added recording hypothesis. -/
theorem edge_fiber_card
    (hStar : ∀ e : Fin r, ∃ b : Fin 2, D.edgeVertex (e,b)=c) (e : Fin r) :
    (pairFiber D c lab e).card = if e ∈ selfEdges D c then 2 else 1 := by
  split
  next he => exact pairFiber_card D c lab e he
  next he =>
    obtain ⟨i,hi,_⟩ := external_edge_fiber_singleton D c lab hStar e he
    simp only [hi,Finset.card_singleton]

/-- The two slots of a self-edge are exactly its two opposite formal sides. -/
theorem self_edge_two_sides (e : Fin r) (he : e ∈ selfEdges D c) :
    ∃ i j : Fin k, i ≠ j ∧ pairFiber D c lab e = {i,j} ∧
      (lab i).val = (e,0) ∧ (lab j).val = (e,1) := by
  let i := lab.symm ⟨(e,0),(mem_selfEdges D c e).mp he 0⟩
  let j := lab.symm ⟨(e,1),(mem_selfEdges D c e).mp he 1⟩
  have hi : (lab i).val=(e,0) := by simp only [i,Equiv.apply_symm_apply]
  have hj : (lab j).val=(e,1) := by simp only [j,Equiv.apply_symm_apply]
  refine ⟨i,j,?_,?_,hi,hj⟩
  · intro hij
    have hb := congrArg (fun a => (lab a).val.2) hij
    norm_num [hi,hj] at hb
  · ext a
    rw [mem_pairFiber,Finset.mem_insert,Finset.mem_singleton]
    constructor
    · intro ha
      have ha' : (lab a).val.1=e := ha
      have hb : (lab a).val.2 = 0 ∨ (lab a).val.2 = 1 := by omega
      rcases hb with hb | hb
      · left
        apply lab.injective
        apply Subtype.ext
        exact (Prod.ext ha' hb).trans hi.symm
      · right
        apply lab.injective
        apply Subtype.ext
        exact (Prod.ext ha' hb).trans hj.symm
    · rintro (rfl | rfl)
      · exact congrArg Prod.fst hi
      · exact congrArg Prod.fst hj

end WP.V5.Stage1.ActualRecording
