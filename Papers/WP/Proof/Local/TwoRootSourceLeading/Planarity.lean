import Papers.WP.Proof.Combinatorics.LeadingLimit.Model

/-! Selected genera of every genuine leading candidate vanish. This
uses the original leading condition, not a planar-model assumption. -/
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
universe u v
namespace WP.V5.Stage1.PairSourceLeading
open WP.External WP.Critical WP.V5.Stage1.LeadingCandidates WP.V5.Stage1.LeadingLimit

/-- Every selected root of an ORIGINAL leading candidate has genus zero. -/
theorem candidate_selected_genus_zero {r q : ℕ} (S : CutSkeleton r q)
    (U : Finset (Fin q)) (h : Fin q→ℕ) (root : Fin q)
    (hr : root∈leadingCandidates S U h) (i : Fin q) (hi : i∈U) : h i=0:=by
  have hs : (∑j∈U,h j)=0:=(Finset.mem_filter.mp hr).2.2.1
  have hh : h i≤∑j∈U,h j:=Finset.single_le_sum (fun j _=>Nat.zero_le (h j)) hi
  omega

/-- Nonplanar selected root types contribute exactly zero to the WHOLE
fixed model, before any length integration or limiting argument. -/
theorem fixed_model_zero_of_nonplanar_selected_genus
    (P : WP.PsiTheory) (G : WeilPeterssonGeometry.{u,v} P) {r q : ℕ}
    (S : CutSkeleton r q) (U : Finset (Fin q)) (h d : Fin q→ℕ)
    (i : Fin q) (hi : i∈U) (hpos : h i≠0) (lam : ℝ) (x : Fin r→ℝ) :
    fixedModel P G S U h d lam x=0:=by
  unfold fixedModel
  apply Finset.sum_eq_zero
  intro root hr
  exact False.elim (hpos (candidate_selected_genus_zero S U h root hr i hi))

end WP.V5.Stage1.PairSourceLeading
