import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingStarProfile

/-! The complementary type determines the full cut graph including the old labels. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed

open WP.External
variable {g n r : ℕ} {i : Fin n} {D E : MulticurveCutData n r}

namespace Star

variable (P : Star g i D)

theorem single_vertex {e : Fin r} (h : ∀ f, P.far f = P.far e) (t : Fin n) :
    D.cuspVertex t = P.far e ↔ D.cuspVertex t ≠ D.cuspVertex i := by
  constructor
  · exact fun ht => ht.symm ▸ P.outer e
  intro ht
  obtain ⟨f,hf⟩ := P.outer_cases ht
  exact hf.symm.trans (h f)

theorem exterior_iso {D E : MulticurveCutData n 1} (P : Star g i D) (Q : Star g i E)
    (h : ∀ t, D.cuspVertex t = D.cuspVertex i ↔ E.cuspVertex t = E.cuspVertex i) :
    Nonempty (D.Isomorphism E) := by
  refine P.iso Q (fun e f => by simp [Subsingleton.elim e f]) ?_ ?_
  · intro e
    have hp := P.one_outer e (fun f => congrArg _ (Subsingleton.elim f e))
    have hq := Q.one_outer e (fun f => congrArg _ (Subsingleton.elim f e))
    omega
  intro t e
  rw [P.single_vertex (e := e) (fun f => congrArg _ (Subsingleton.elim f e)),
    Q.single_vertex (e := e) (fun f => congrArg _ (Subsingleton.elim f e))]
  exact not_congr (h t)

end Star

namespace Star

variable {S : Fixed} {i : Fin S.n} {L : List ℝ}
variable {D E : MulticurveCutData S.n 2}
variable (B : BoundaryList S i L) (P : Star S.g i D) (Q : Star S.g i E)

theorem at_one (h : P.far 0 = P.far 1) (e : Fin 2) : P.far e = P.far 0 := by
  fin_cases e
  · rfl
  exact h.symm

theorem at_second (h : P.far 0 ≠ P.far 1) (t : Fin S.n) :
    D.cuspVertex t = P.far 1 ↔ D.cuspVertex t ≠ D.cuspVertex i ∧
      D.cuspVertex t ≠ P.far 0 := by
  constructor
  · intro he
    rw [he]
    exact ⟨P.outer _,h.symm⟩
  rintro ⟨hv,hw⟩
  obtain ⟨e,he⟩ := P.outer_cases hv
  fin_cases e
  · exact (hw he.symm).elim
  exact he.symm

theorem slots_eq (hm : P.leftSlots B = Q.leftSlots B) (t : Fin S.n) :
    D.cuspVertex t = P.far 0 ↔ E.cuspVertex t = Q.far 0 := by
  by_cases ht : t = i
  · rw [ht]
    exact iff_of_false (P.outer _).symm (Q.outer _).symm
  let a := B.get.symm ⟨t,ht⟩
  have ha : (B.get a).val = t := congrArg Subtype.val (B.get.apply_symm_apply ⟨t,ht⟩)
  rw [← ha,← left_mem,← left_mem,hm]

theorem classes (h : ∀ t, D.cuspVertex t = D.cuspVertex i ↔ E.cuspVertex t = E.cuspVertex i) :
    P.profile B = Q.profile B ↔ Nonempty (D.Isomorphism E) := by
  refine ⟨?_,fun ⟨φ⟩ => P.iso_profile B Q φ⟩
  rw [profile_eq]
  rintro ⟨he,hh⟩
  refine P.iso Q ?_ ?_ ?_
  · intro e f
    fin_cases e <;> fin_cases f
    · exact iff_of_true rfl rfl
    · exact he
    · exact (eq_comm.trans he).trans eq_comm
    exact iff_of_true rfl rfl
  · intro e
    by_cases hp : P.far 0 = P.far 1
    · have hq := he.mp hp
      have ha := P.one_outer 0 (P.at_one hp)
      have hb := Q.one_outer 0 (Q.at_one hq)
      rw [P.at_one hp,Q.at_one hq]
      omega
    have ha := P.two_outer hp
    have hb := Q.two_outer (mt he.mpr hp)
    have hc := (hh hp).1
    fin_cases e
    · exact hc.symm
    change E.genus (Q.far 1) = D.genus (P.far 1)
    omega
  intro t e
  by_cases hp : P.far 0 = P.far 1
  · have hq := he.mp hp
    rw [P.at_one hp,Q.at_one hq,P.single_vertex (P.at_one hp),Q.single_vertex (Q.at_one hq)]
    exact not_congr (h t)
  have hc := P.slots_eq B Q (hh hp).2 t
  fin_cases e
  · exact hc
  change D.cuspVertex t = P.far 1 ↔ E.cuspVertex t = Q.far 1
  rw [P.at_second hp,Q.at_second (mt he.mpr hp)]
  exact and_congr (not_congr (h t)) (not_congr hc)

end Star
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed
