import Papers.WP.Proof.Local.SourceRootTypes.Bounded

/-! The exact original bounded root-genus/root-cusp partition. All n and
empty root cusp fibres are retained; no exterior assignment is chosen. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
open scoped Classical BigOperators
namespace WP.V5.RootType
open WP.External WP.V5.Local.CutSlot
variable {n r:ℕ}(D:MulticurveCutData n r)

/-- The original root genus and cusp count, rather than arbitrary auxiliary
labels, partition every budget-admissible actual root exactly once. -/
theorem actual_root_type_partition (B k:ℕ)(w:Fin D.components→ℝ) :
 (∑h:Fin (B+1),∑a:Fin (B+1),∑c:Fin D.components,
   if D.genus c=h.val ∧cuspCount D c=a.val ∧2*h.val+a.val+k≤B then w c else 0)=
 ∑c:Fin D.components,if 2*D.genus c+cuspCount D c+k≤B then w c else 0 := by
 let term(h a:Fin (B+1))(c:Fin D.components):ℝ:=
   if D.genus c=h.val ∧cuspCount D c=a.val ∧2*h.val+a.val+k≤B then w c else 0
 change (∑h:Fin (B+1),∑a:Fin (B+1),∑c:Fin D.components,term h a c)=_
 have hs(h:Fin (B+1)):(∑a:Fin (B+1),∑c:Fin D.components,term h a c)=
   ∑c:Fin D.components,∑a:Fin (B+1),term h a c:=Finset.sum_comm
 simp_rw [hs]
 rw [Finset.sum_comm]
 apply Finset.sum_congr rfl
 intro c _hc
 by_cases hB:2*D.genus c+cuspCount D c+k≤B
 · rw [ite_eq_left hB]
   let h0:Fin (B+1):=⟨D.genus c,by omega⟩
   let a0:Fin (B+1):=⟨cuspCount D c,by omega⟩
   rw [Finset.sum_eq_single h0]
   · rw [Finset.sum_eq_single a0]
     · exact ite_eq_left ⟨rfl,rfl,hB⟩
     · intro a _ha hne
       exact ite_eq_right (fun h=>hne (Fin.ext h.2.1.symm))
     · intro hn
       exact False.elim (hn (Finset.mem_univ a0))
   · intro h _hh hne
     apply Finset.sum_eq_zero
     intro a _ha
     exact ite_eq_right (fun hh=>hne (Fin.ext hh.1.symm))
   · intro hn
     exact False.elim (hn (Finset.mem_univ h0))
 · rw [ite_eq_right hB]
   apply Finset.sum_eq_zero
   intro h _hh
   apply Finset.sum_eq_zero
   intro a _ha
   apply ite_eq_right
   intro hAll
   exact hB (by simpa only [←hAll.1,←hAll.2.1] using hAll.2.2)

end WP.V5.RootType
