import Papers.WP.Proof.Local.FullTwoCarrierMatching.EmptyReading

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Classical
namespace WP.V5.Stage1.FullJointMatching
open WP.External WP.V5.Local WP.V5.Local.CutSlot WP.V5.SourceUnbox
variable {n r k1 k2:ℕ}(D:MulticurveCutData n r)(c d:Fin D.components)
 (p:FullSlotPattern (k1+k2))(hEmpty:p.blocks=∅)(M:EmptyMatching D c d p hEmpty)

/-- Flat readers avoid dependent-Sigma casts; these are the original data. -/
def emptyVertex:Fin D.components≃Fin 2:=M.2.2.val.vertexEquiv

def emptyFlip:Fin r→Bool:=M.2.2.val.flip

@[simp] theorem emptyVertex_first:emptyVertex D c d p hEmpty M c=0:=M.2.2.property.1
@[simp] theorem emptyVertex_second:emptyVertex D c d p hEmpty M d=1:=M.2.2.property.2

/-- Ordered roots force the entire vertex map; exchanging them is forbidden. -/
theorem emptyVertex_forced (v:Fin D.components):
    emptyVertex D c d p hEmpty M v=if v=c then (0:Fin 2) else 1:=by
  rcases emptyMatching_all_roots D c d p hEmpty M v with h|h
  · subst v
    rw [ite_eq_left rfl,emptyVertex_first]
  · subst v
    rw [ite_eq_right (empty_matching_roots_distinct D c d p hEmpty M).symm,emptyVertex_second]

/-- Original cusp labels force every stored cusp colour pointwise. -/
theorem emptyCusp_forced (i:Fin n):
    M.1 i=if D.cuspVertex i=c then (0:Fin 2) else 1 := by
  exact (M.2.2.val.cusp_eq i).symm.trans (emptyVertex_forced D c d p hEmpty M (D.cuspVertex i))

/-- Equality of every actual data component is equality of complete matchings. -/
theorem emptyMatching_data_ext (N:EmptyMatching D c d p hEmpty)
    (hcs:M.1=N.1)(he:M.2.1=N.2.1)
    (hv:emptyVertex D c d p hEmpty M=emptyVertex D c d p hEmpty N)
    (hf:emptyFlip D c d p hEmpty M=emptyFlip D c d p hEmpty N):M=N := by
  rcases M with ⟨cs,e,I,h0,h1⟩
  rcases N with ⟨cs',e',J,h0',h1'⟩
  change cs=cs' at hcs
  cases hcs
  change e=e' at he
  cases he
  change I.vertexEquiv=J.vertexEquiv at hv
  change I.flip=J.flip at hf
  have hI:I=J:=WP.V5.CutMatching.isomorphism_ext I J hv hf
  cases hI
  rfl

end WP.V5.Stage1.FullJointMatching
