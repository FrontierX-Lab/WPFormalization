import Papers.WP.Proof.External.MulticurveCutIsomorphism
import Papers.WP.Proof.Statements.Boundary

/-! Actual finite edge relabelling, preserving every original cusp and BOTH
loop halfsides. These are literal finite cut descriptors, not new geometry. -/
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
namespace WP.V5.CutEdgeReindex
open WP.External
variable {n r s t:ℕ}(D:MulticurveCutData n r)(e:Fin s≃Fin r)

/-- Pull back only the actual ordered physical edge labels. -/
@[reducible] def edgePullback : MulticurveCutData n s where
  components:=D.components
  genus:=D.genus
  cuspVertex:=D.cuspVertex
  edgeVertex q:=D.edgeVertex (e q.1,q.2)

theorem edgePullback_refl : edgePullback D (Equiv.refl (Fin r))=D := by
  cases D
  rfl

theorem edgePullback_trans (f:Fin t≃Fin s) :
    edgePullback (edgePullback D e) f=edgePullback D (f.trans e) := rfl

/-- Both physical germs of each actual edge move together. -/
def halfSideEquiv : (Fin s×Fin 2)≃(Fin r×Fin 2) :=
  Equiv.prodCongr e (Equiv.refl (Fin 2))

def completeBoundaryEquiv (c:Fin D.components) :
    (edgePullback D e).Boundary c≃D.Boundary c :=
  Equiv.sumCongr (Equiv.refl _)
    ((halfSideEquiv e).subtypeEquiv (by intro q;rfl))

def completeBoundaryIndexEquiv (c:Fin D.components) :
    Fin ((edgePullback D e).boundaryCount c)≃Fin (D.boundaryCount c) :=
  (Fintype.equivFin _).symm.trans ((completeBoundaryEquiv D e c).trans (Fintype.equivFin _))

theorem complete_boundary_length_vector (x:Fin r→ℝ)(c:Fin D.components) :
    D.boundaryLengths x c∘completeBoundaryIndexEquiv D e c=
      (edgePullback D e).boundaryLengths (x∘e) c := by
  funext i
  have hi:(Fintype.equivFin (D.Boundary c)).symm (completeBoundaryIndexEquiv D e c i)=
      completeBoundaryEquiv D e c ((Fintype.equivFin _).symm i):=
    (Fintype.equivFin _).symm_apply_apply _
  simp only [Function.comp_apply,MulticurveCutData.boundaryLengths,hi]
  generalize (Fintype.equivFin ((edgePullback D e).Boundary c)).symm i=b
  cases b <;> rfl

theorem complete_boundary_count (c:Fin D.components) :
    (edgePullback D e).boundaryCount c=D.boundaryCount c :=
  Fintype.card_congr (completeBoundaryEquiv D e c)

theorem edgePullback_stable (st:∀c,WP.Stable (D.genus c) (D.boundaryCount c)) :
    ∀c,WP.Stable ((edgePullback D e).genus c) ((edgePullback D e).boundaryCount c) := by
  intro c
  change WP.Stable (D.genus c) ((edgePullback D e).boundaryCount c)
  rw [complete_boundary_count]
  exact st c

/-- ONE physical Jacobian is unchanged; no r! has been removed. -/
theorem physical_jacobian (x:Fin r→ℝ) :
    (∏i:Fin s,x (e i))=∏i:Fin r,x i :=e.prod_comp x

end WP.V5.CutEdgeReindex
