import Papers.WP.Proof.Local.FullTwoCarrierAdmissible.FixedCatalogue
import Papers.WP.Proof.Local.TwoRootIndependentKernel.Indices

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Classical
namespace WP.V5.Stage1.PairFixedTypes
open WP.External WP.V5.Local WP.V5.Local.CutSlot WP.V5.Local.TupleIntegral
open WP.V5.Stage1.JointPositiveKernel WP.V5.Stage1.TwoRootSplitFunctor

/-- Literal ordered root genus and original cusp count. Degrees are
kept separately by the original two fixed slot sets. -/
def Matches {n r:ℕ}(D:MulticurveCutData n r)(roots:Fin 2→Fin D.components)
    (h a:Fin 2→ℕ):Prop:=∀i,D.genus (roots i)=h i ∧ cuspCount D (roots i)=a i

/-- Whole cut isomorphisms preserve each ORDERED root type. This uses
the actual original cusp-index bijection, not only the total cusp sum. -/
theorem matches_isomorphism {n r:ℕ}(D E:MulticurveCutData n r)
    (I:D.Isomorphism E)(roots:Fin 2→Fin D.components)(targets:Fin 2→Fin E.components)
    (hRoots:∀i,I.vertexEquiv (roots i)=targets i)(h a:Fin 2→ℕ):
    Matches D roots h a↔Matches E targets h a:=by
  have hg(i:Fin 2):E.genus (targets i)=D.genus (roots i):=by
    simpa only [hRoots i] using I.genus_eq (roots i)
  have hc(i:Fin 2):cuspCount E (targets i)=cuspCount D (roots i):=by
    simpa only [hRoots i] using (cusp_count_isomorphism D E I (roots i)).symm
  simp only [Matches,hg,hc]

end WP.V5.Stage1.PairFixedTypes
