import Papers.WP.Proof.Tight.JointCuspPaint

/-! A protected sector cannot be forced to die by deleting mostly free labels.
Every internal edge that can contribute to the forced sector occurs twice
in the incidence sum and once in the triangle estimate. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut.TightAssignedPrune
open WP.External PantsVertex PantsPruning PrunedWeights

variable {n k : ℕ} (A : MulticurveCutData n k) (S : Fin n → Prop)
  (ht : ∀ v, A.boundaryCount v = 3)

include ht in
theorem solitary {i j : Fin n} (hi : ¬ S i) (hj : ¬ S j)
    (hv : A.cuspVertex i = A.cuspVertex j) (h : closed A S (.inl j)) : i = j := by
  by_contra hne
  have hnever (m : ℕ) : ¬ stage A S m (.inl j) := by
    induction m with
    | zero => exact hj
    | succ m ih =>
      have hn : ¬ stage A S m (.inl i) :=
        fun h => ih (cusp_source A S i hi h _ hv (.inl ⟨j, rfl⟩))
      rintro (h|⟨v,x,y,b,hb,hxy,hx,hy⟩)
      · exact ih h
      rcases b with b|b
      · have hbj : b.val = j := Sum.inl.inj hb
        have hv' := b.property.symm.trans (congrArg A.cuspVertex hbj)
        subst v
        let a : A.Boundary (A.cuspVertex j) := .inl ⟨i, hv⟩
        have hxi : x ≠ a := fun he => hn (show stage A S m (index A _ a) from he ▸ hx)
        have hyi : y ≠ a := fun he => hn (show stage A S m (index A _ a) from he ▸ hy)
        have hxj : x ≠ .inl b := fun he => ih (((congrArg (index A _) he).trans hb) ▸ hx)
        have hyj : y ≠ .inl b := fun he => ih (((congrArg (index A _) he).trans hb) ▸ hy)
        have heq : a = .inl b := trivalent (ht _) x y _ _ hxy hxi hxj hyi hyj
        exact hne ((congrArg Subtype.val (Sum.inl.inj heq)).trans hbj)
      exact Sum.inr_ne_inl hb
  exact hnever h.choose h.choose_spec

set_option maxHeartbeats 1200000 in
-- Account for the whole set of forced internal cuffs simultaneously.
include ht in
theorem bound (w : Fin n ⊕ Fin k → ℕ) (hw : Triangle A w)
    (j : Fin n) (hj : ¬ S j) (h : closed A S (.inl j)) [DecidablePred S] :
    w (.inl j) ≤ ∑ i, if S i then w (.inl i) else 0 := by
  classical
  let F := Finset.univ.filter (fun e => closed A S (.inr e))
  let U := F.image (source A S)
  let V := insert (A.cuspVertex j) U
  have hF (e) (he : e ∈ F) : closed A S (.inr e) := (Finset.mem_filter.mp he).2
  have hjU : A.cuspVertex j ∉ U := by
    intro h
    obtain ⟨e,he,hv⟩ := Finset.mem_image.mp h
    exact hj (cusp_selected A S ht (hF _ he) j hv.symm)
  have hU : 2 * (∑ e ∈ F, w (.inr e)) ≤ ∑ v ∈ U, around A w v := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum_of_injOn (source A S)
    · exact fun a ha b hb h => unique_sender A S ht (hF _ ha) (hF _ hb) h
    · exact fun _ h => h
    · exact fun e _ => hw _ (sideSlot A e (out A S e))
    exact fun _ _ _ => Nat.zero_le _
  have hV : 2 * w (.inl j) + 2 * (∑ e ∈ F, w (.inr e)) ≤ ∑ v ∈ V, around A w v := by
    rw [Finset.sum_insert hjU]
    exact add_le_add (hw _ (.inl ⟨j, rfl⟩)) hU
  have hi : (∑ i, if A.cuspVertex i ∈ V then w (.inl i) else 0) ≤
      (∑ i, if S i then w (.inl i) else 0) + w (.inl j) := by
    have hc : w (.inl j) = ∑ i, if i = j then w (.inl i) else 0 := by simp
    conv_rhs => rhs; rw [hc]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    split
    · rename_i hv
      by_cases hi : S i
      · rw [ite_eq_left hi]
        exact Nat.le_add_right _ _
      have hij : i = j := by
        rcases Finset.mem_insert.mp hv with hv|hv
        · exact solitary A S ht hi hj hv h
        obtain ⟨e,he,hv⟩ := Finset.mem_image.mp hv
        exact (hi (cusp_selected A S ht (hF _ he) i hv.symm)).elim
      rw [ite_eq_left hij]
      omega
    exact Nat.zero_le _
  have he : (∑ e, ∑ s, if A.edgeVertex (e, s) ∈ V then w (.inr e) else 0) ≤
      2 * ∑ e ∈ F, w (.inr e) := by
    unfold F
    rw [Finset.sum_filter, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro e _
    have hh (s) (hs : A.edgeVertex (e,s) ∈ V) : closed A S (.inr e) := by
      rcases Finset.mem_insert.mp hs with hv|hv
      · exact ⟨_, cusp_source A S j hj h.choose_spec _ rfl (.inr ⟨(e, s),hv⟩)⟩
      obtain ⟨f,hf,hv⟩ := Finset.mem_image.mp hv
      by_cases he : (e,s) = (f,out A S f)
      · have hef : e = f := congrArg Prod.fst he
        rw [hef]
        exact hF _ hf
      exact (earlier A S ht (hF _ hf) e s hv.symm he).1
    rw [Fin.sum_univ_two]
    by_cases hc : closed A S (.inr e)
    · rw [ite_eq_left hc]
      split_ifs <;> omega
    rw [ite_eq_right (mt (hh 0) hc), ite_eq_right (mt (hh 1) hc), ite_eq_right hc]
    simp
  rw [incidences] at hV
  omega

end WP.V5.GenuineChildCut.TightAssignedPrune
end
