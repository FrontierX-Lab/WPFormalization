import Papers.WP.Proof.Local.TwoRootFixedEdgeRigidity.Rigidity
import Papers.WP.Proof.Local.CutMatchingMultiplicity.Torsor

/-! Whole rooted matching data, retaining both root colours and the full
physical edge-flip vector. No cardinality or result is a field. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace WP.V5.Stage1.RootedMatchingIndex
open WP.External
variable {n r : ℕ} (D E : MulticurveCutData n r)
  (rootsD : Fin 2→Fin D.components) (rootsE : Fin 2→Fin E.components)

def RootedMatching := {I : D.Isomorphism E // ∀i : Fin 2,I.vertexEquiv (rootsD i)=rootsE i}

end WP.V5.Stage1.RootedMatchingIndex
