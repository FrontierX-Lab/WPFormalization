import Papers.WP.Proof.Local.CutTree.Classical

/-! Serre's independent finite-generator lemma, applied to the TRUE cut
action. The conclusion is some actual cut component, not necessarily a filled
support component. Excluding a complementary pants vertex is still OPEN. -/

noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Local.CutTree
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint
variable (Gamma : SurfaceGroup) {m : ℕ} (cut : Fin m → PSLAxis Gamma)

/-- The two ELLIPTICITY premises must be proved for the real based words.
They are not supplied by the classical cut-tree input. The result keeps
existence of an actual common vertex/subgroup membership in the conclusion. -/
theorem generated_group_fixes_component (hsimple : IsSimpleCut Gamma cut)
    (B : Finset (Deck Gamma))
    (hB : ∀ a ∈ B, ∃ c : Vertex Gamma cut, componentAction Gamma cut a c = c)
    (hBB : ∀ a ∈ B, ∀ b ∈ B,
      ∃ c : Vertex Gamma cut, componentAction Gamma cut (a * b) c = c) :
    ∃ c : Vertex Gamma cut, Subgroup.closure (↑B : Set (Deck Gamma)) ≤
      componentStabilizer Gamma cut c := by
  obtain ⟨hTree, hAdj, hInv, _⟩ := Classical.dual_cut_tree Gamma cut hsimple
  obtain ⟨c, hc⟩ := TreeActions.common_fixed_vertex (dualGraph Gamma cut) hTree
    (componentAction Gamma cut) hAdj hInv B hB hBB
  refine ⟨c, (Subgroup.closure_le _).2 ?_⟩
  intro a ha
  exact hc a ha

end WP.V5.Local.CutTree
