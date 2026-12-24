import Papers.WP.Proof.Local.TwoRootSourceLeading.Planarity
import Papers.WP.Proof.Local.TwoRootLeadingWeighted.WeightedSum

/-! Removing the whole fixed finite inherited-genus box once: all its
nonzero terms vanish by the genuine original leading condition. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open scoped Classical BigOperators ENNReal
namespace WP.V5.Stage1.PairSourceLeading
open WP.V5.SourceSlotRealization
open WP.External WP.Critical WP.V5.Local WP.V5.Stage1.TwoRootSkeleton
open WP.V5.Stage1.TwoRootLeading WP.V5.Stage1.LeadingLimit WP.V5.Stage1.LeadingCandidates

/-- A nonzero ordered two-entry genus index contributes no fixed model.
The conclusion is derived from both selected roots; no planar field. -/
theorem two_root_fixed_model_zero_of_nonzero_genus_index
    (P : WP.PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    {k1 k2 M : ℕ} (p : SlotPattern (k1+k2)) (t : Fin 2→Fin (M+3))
    (ht : t≠fun _=>0) (d : Fin (Fintype.card (Vertex p)+1)→ℕ)
    (lam : ℝ) (x : Fin (Fintype.card p.Edge)→ℝ) :
    fixedModel P G (twoRootSkeleton p (Equiv.refl _)) (roots p)
      (fun v=>if v=selectedRoots p 0 then (t 0).val else (t 1).val) d lam x=0:=by
  let h:=fun v : Fin (Fintype.card (Vertex p)+1)=>if v=selectedRoots p 0 then (t 0).val else (t 1).val
  have h10 : selectedRoots p 1≠selectedRoots p 0:=by
    intro he
    exact (by decide : (1 : Fin 2)≠0) (selectedRoots_injective p he)
  have hnot : h (selectedRoots p 0)≠0 ∨ h (selectedRoots p 1)≠0:=by
    by_contra hn
    simp only [not_or,not_not] at hn
    have ht0 : (t 0).val=0:=by simpa only [h,ite_true] using hn.1
    have ht1 : (t 1).val=0:=by simpa only [h,ite_eq_right h10] using hn.2
    apply ht
    funext i
    fin_cases i
    · exact Fin.ext ht0
    · exact Fin.ext ht1
  rcases hnot with hn|hn
  · exact fixed_model_zero_of_nonplanar_selected_genus P G _ _ h d (selectedRoots p 0)
      (by simp [roots]) hn lam x
  · exact fixed_model_zero_of_nonplanar_selected_genus P G _ _ h d (selectedRoots p 1)
      (by simp [roots]) hn lam x

/-- Finite support at the single all-zero inherited-genus index leaves
coefficient one, independently of the size of the finite box. -/
theorem genus_index_sum_eq_zero_index {M : ℕ}
    (V : (Fin 2→Fin (M+3))→ℝ≥0∞)
    (hV : ∀t,t≠(fun _=>0)→V t=0) :
    (∑t,V t)=V (fun _=>0):=by
  classical
  apply Finset.sum_eq_single (fun _=>0)
  · intro t _ht hne
    exact hV t hne
  · intro hmiss
    exact False.elim (hmiss (Finset.mem_univ _))

end WP.V5.Stage1.PairSourceLeading
