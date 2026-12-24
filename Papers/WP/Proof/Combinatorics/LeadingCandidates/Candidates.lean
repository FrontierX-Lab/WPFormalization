import Papers.WP.Proof.Combinatorics.LeadingCandidates.Delta

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
noncomputable section
open scoped BigOperators Classical
namespace WP.V5.Stage1.LeadingCandidates
open WP.External WP.Critical WP.V5.Stage1.RootedGenus WP.V5.Stage1.ProfileCover
open WP.V5.Stage1.ProfileNonleading WP.V5.Stage1.RootedLeading
variable {r q : ℕ}

/-- Fixed ORIGINAL exterior root candidates. The test genus is one; proved
positive-genus invariance below makes this finite set independent of g,n. -/
def leadingCandidates (S : CutSkeleton r q) (U : Finset (Fin q)) (h : Fin q → ℕ) : Finset (Fin q) :=
  Finset.univ.filter (fun root => root∉U ∧ OriginalLeading S U h (parentGenus root 1))

lemma candidate_outside (S : CutSkeleton r q) (U : Finset (Fin q)) (h : Fin q → ℕ)
    (root : Fin q) (hr : root∈leadingCandidates S U h) : root∉U := (Finset.mem_filter.mp hr).2.1

/-- For EVERY positive genus, the complete original leading Euler/genus
family is EXACTLY the image of the fixed ORIGINAL root candidate set.
No genus-dependent cardinality, root enumeration or class existence field
is supplied. All impossible candidate/selected-root cases remain empty. -/
theorem leading_genus_family_eq_image (S : CutSkeleton r q) (hS : S.Connected)
    (U : Finset (Fin q)) (hU : U.Nonempty) (h : Fin q → ℕ)
    (hCover : ∀ e : Fin r, S.edgeVertex (e,0)∈U ∨ S.edgeVertex (e,1)∈U)
    (g : ℕ) (hg : 1 ≤ g) :
    (completeGenusFamily r U h g).filter (OriginalLeading S U h)=
      (leadingCandidates S U h).image (fun root => parentGenus root g) := by
  ext a
  constructor
  · intro ha
    obtain ⟨haf,hL⟩ := Finset.mem_filter.mp ha
    have he := (completeGenusFamily_exact S hS U h g a).mp haf
    obtain ⟨root,hm,hr,hz⟩ := original_leading_genus_root S hS U hU h a he.1 he.2 hCover hL
    have hnot : root∉U := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hm).1).2
    have hvec : a=parentGenus root g := by
      funext i
      by_cases hi : i=root
      · subst i;simp only [parentGenus,ite_true];exact hr
      · simp only [parentGenus,ite_eq_right hi];exact hz i hi
    have hLg : OriginalLeading S U h (parentGenus root g) := by rw [←hvec];exact hL
    have hL1 := (originalLeading_parent_iff S hS U hU h root g hg).mp hLg
    exact Finset.mem_image.mpr ⟨root,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hnot,hL1⟩,hvec.symm⟩
  · intro ha
    obtain ⟨root,hr,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨hnot,hL1⟩ := (Finset.mem_filter.mp hr).2
    have hLg := (originalLeading_parent_iff S hS U hU h root g hg).mpr hL1
    have hroots : ∀ i∈U, parentGenus root g i=h i := by
      intro i hi
      have hgen := hL1.1
      have hb : h i ≤ ∑ i∈U, h i := Finset.single_le_sum (fun j _ => Nat.zero_le (h j)) hi
      have hne : i≠root := by intro he;subst i;exact hnot hi
      simp only [parentGenus,ite_eq_right hne]
      omega
    have hcomp := original_leading_components S hS U hU h (parentGenus root 1) hCover hL1
    have hEuler : (∑ i, parentGenus root g i)+r+1=g+q := by rw [parentGenus_sum,hcomp];omega
    exact Finset.mem_filter.mpr ⟨(completeGenusFamily_exact S hS U h g _).mpr ⟨hroots,hEuler⟩,hLg⟩

end WP.V5.Stage1.LeadingCandidates
