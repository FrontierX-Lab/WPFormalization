import Papers.WP.Proof.Local.GenuineCutModuli.DescriptorPantsRefinement

/-! Compare the original stock and prescribed child pants diagrams
using their incidence reads in the same native ambient fine catalogue. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false

namespace WP.V5.GenuineChildCut

open WP.External

variable {n r k m q : ℕ} (Q : MulticurveCutData n r) (c : Fin Q.components)
  (F : MulticurveCutData n k) (X T : MulticurveCutData m q)

/-- A retained named end of the original child is either the actual
ambient marked cusp or the original marked signed coarse half-cuff. -/
def original_retained_end_fine_vertex (ι : Fin r ↪ Fin k) (b : Q.Boundary c) : Fin F.components :=
  match b with
  | .inl p => F.cuspVertex p.val
  | .inr p => F.edgeVertex (ι p.val.1,p.val.2)

/-- Matching the exact ambient fine labels of every individual end
identifies the whole labelled stock child diagram, including loop incidences. -/
def original_child_pants_isomorphism_of_native_labels
    (ι : Fin r ↪ Fin k) (inside : Fin q ↪ Fin k) (idx : Q.Boundary c ≃ Fin m)
    {Y : Type*} (read : Fin X.components ≃ Y) (name : Y → Fin F.components)
    (target : Y ≃ Fin T.components) (hZero : ∀ v, X.genus v = 0)
    (hZero' : ∀ v, T.genus v = 0)
    (hStockEnd : ∀ j : Q.Boundary c,
      name (read (X.cuspVertex (idx j))) = original_retained_end_fine_vertex Q c F ι j)
    (hTargetEnd : ∀ (j : Q.Boundary c) u,
      name u = original_retained_end_fine_vertex Q c F ι j → target u = T.cuspVertex (idx j))
    (ε₀ ε₁ : Fin q → Bool)
    (hStockSide : ∀ (i : Fin q) (j : Fin 2),
      name (read (X.edgeVertex (i,j))) = F.edgeVertex (inside i,if ε₀ i then j.rev else j))
    (hTargetSide : ∀ (i : Fin q) (j : Fin 2) u,
      name u = F.edgeVertex (inside i,j) → target u = T.edgeVertex (i,if ε₁ i then j.rev else j)) :
    X.Isomorphism T where
  vertexEquiv := read.trans target
  flip := fun i => ε₀ i ^^ ε₁ i
  genus_eq v := (hZero' _).trans (hZero v).symm
  cusp_eq i := by
    obtain ⟨j,rfl⟩ := idx.surjective i
    exact hTargetEnd j _ (hStockEnd j)
  edge_eq i j := by
    change target (read (X.edgeVertex (i,j))) = _
    rw [hTargetSide i _ _ (hStockSide i j)]
    cases ε₀ i <;> cases ε₁ i <;> simp

end WP.V5.GenuineChildCut
