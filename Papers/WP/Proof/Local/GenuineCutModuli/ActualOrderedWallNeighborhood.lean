import Papers.WP.Proof.Local.GenuineCutModuli.ActualSingleVertexWPIntegral
import Papers.WP.Proof.Local.CutTree.WallGerms

/-! The two distinct marked incident chambers exhaust every physical wall germ. -/
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane
namespace WP.V5.Local.CutTree
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint

theorem ordered_wall_neighborhood (Γ : SurfaceGroup) {r : ℕ}
    (b : Fin r → PSLAxis Γ) (hb : IsSimpleCut Γ b) (M : LiftedWall Γ b)
    (v : Fin 2 → Vertex Γ b) (hne : v 0 ≠ v 1)
    (hside : ∀ j, M.val ⊆ frontier (componentRegion Γ b (v j)))
    {x : ℍ} (hx : x ∈ M.val) :
    ∃ U : Set ℍ, IsOpen U ∧ x ∈ U ∧
      ∀ y ∈ U, y ∉ M.val → ∃ j, y ∈ componentRegion Γ b (v j) := by
  obtain ⟨c,d,_,_,_,_,_,h⟩ := wall_two_chambers Γ b hb M
  obtain ⟨U,ho,hu,hU⟩ := h x hx
  have ht (j) : v j = c ∨ v j = d := by
    obtain ⟨y,hy,hy'⟩ := (mem_closure_iff.mp (hside j hx).1) U ho hu
    rcases hU hy with (hm|hc)|hd
    · apply False.elim
      apply hy'.1
      rw [preimage_downstairsCut_eq_liftedWalls]
      exact mem_iUnion.mpr ⟨M,hm⟩
    · exact Or.inl (hy'.2.symm.trans hc.2)
    · exact Or.inr (hy'.2.symm.trans hd.2)
  have hp : (v 0 = c ∧ v 1 = d) ∨ (v 0 = d ∧ v 1 = c) := by
    rcases ht 0 with h0|h0 <;> rcases ht 1 with h1|h1
    · exact False.elim (hne (h0.trans h1.symm))
    · exact Or.inl ⟨h0,h1⟩
    · exact Or.inr ⟨h0,h1⟩
    · exact False.elim (hne (h0.trans h1.symm))
  refine ⟨U,ho,hu,?_⟩
  intro y hy hnot
  rcases hU hy with (hm|hc)|hd
  · exact False.elim (hnot hm)
  · rcases hp with h|h
    · exact ⟨0,h.1.symm ▸ hc⟩
    · exact ⟨1,h.2.symm ▸ hc⟩
  · rcases hp with h|h
    · exact ⟨1,h.2.symm ▸ hd⟩
    · exact ⟨0,h.1.symm ▸ hd⟩

end WP.V5.Local.CutTree
