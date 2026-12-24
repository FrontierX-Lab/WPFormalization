import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingFineEnds

/-! The coarsened chamber over the root is a singleton fibre of genus zero. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed

open WP.External
variable {g n r : ℕ} {i : Fin n} {D E : MulticurveCutData n r}

namespace Star

variable {q b : ℕ} {ι : Fin q ↪ Fin r} {old : Fin b → Fin n}

namespace Fine

variable {C : MulticurveCutData n q} (P : Fine D i ι old) (f : D.Gluing ι C)

include P f in
theorem fibre (v : Fin D.components) :
    f.vertexMap v = C.cuspVertex i ↔ v = D.cuspVertex i := by
  rw [f.cusp_eq]
  refine ⟨fun h => ?_,congrArg _⟩
  rcases (f.fiber_connected _ _ h.symm).cases_head with h|⟨t,ht,_⟩
  · exact h.symm
  exact (P.isolated t ht).elim

include P f in
theorem genus : C.genus (C.cuspVertex i) = 0 := by
  classical
  have h₁ : Finset.univ.filter (fun v => f.vertexMap v = C.cuspVertex i) =
      {D.cuspVertex i} := by
    ext v
    simp [P.fibre f]
  have h₂ : Finset.univ.filter (fun e => e ∉ range ι ∧
      f.vertexMap (D.edgeVertex (e,0)) = C.cuspVertex i) = ∅ := by
    ext e
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.notMem_empty,iff_false]
    rintro ⟨h,ht⟩
    exact h (P.retained ((P.fibre f _).mp ht))
  have he := f.genus_euler (C.cuspVertex i)
  rw [h₁,h₂,Finset.sum_singleton,P.planar,Finset.card_singleton,Finset.card_empty] at he
  omega

include P f in
theorem cusp_pull {t : Fin n} (h : C.cuspVertex t = C.cuspVertex i) :
    D.cuspVertex t = D.cuspVertex i := (P.fibre f _).mp ((f.cusp_eq t).symm.trans h)

include P f in
theorem edge_pull {e : Fin q} {u : Fin 2} (h : C.edgeVertex (e, u) = C.cuspVertex i) :
    D.edgeVertex (ι e, if f.flip e then u.rev else u) = D.cuspVertex i :=
  (P.fibre f _).mp ((f.edge_eq e u).symm.trans h)

end Fine
end Star
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed
