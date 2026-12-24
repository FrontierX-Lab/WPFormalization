import Papers.WP.Proof.Local.TwoRootSkeleton.RootSides

/-! Normal complete joint nominal data. Constraints fix only the redundant
auxiliary root sum and unused cusp colours; no inverse/count/result is a field. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace WP.V5.Stage1.JointMatching
open WP.External WP.V5.Local WP.V5.SourceSlotRealization WP.V5.Stage1.TwoRootNominal
variable {n r k1 k2 : ℕ} (D : MulticurveCutData n r)
  (c d : Fin D.components) (p : SlotPattern (k1+k2))

/-- Full original edge order, all genus/cusp allocations, the separate
selected cusp colours and a whole TWO-root matching. No Cartesian product
of independent one-root patterns replaces the shared physical seams. -/
def NormalMatching :=
  Σgen : Fin (Fintype.card (Vertex p))→ℕ,
  Σcusps : Fin n→Fin (Fintype.card (Vertex p)),
  Σe : Fin r≃Fin (Fintype.card (SlotPattern.Edge p)),
  Σcol : Fin n→Fin 2,
    {I : D.Isomorphism (nominalTwoCut p gen cusps e (D.genus c) (D.genus d) col) //
      I.vertexEquiv c=Fin.castSucc (root p) ∧
      I.vertexEquiv d=Fin.last (Fintype.card (Vertex p)) ∧
      gen (root p)=D.genus c+D.genus d ∧
      ∀i,cusps i≠root p→col i=1}

end WP.V5.Stage1.JointMatching
