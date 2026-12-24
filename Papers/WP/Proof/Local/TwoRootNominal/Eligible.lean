import Papers.WP.Proof.Local.TwoRootNominal.Reconstruction
import Papers.WP.Proof.Local.TwoRootContraction.Actual

/-! Actual normal eligibility supplies every auxiliary prerequisite. No
HasExterior, single-root edge-cover, desired inverse or WP result is assumed. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Classical BigOperators
namespace WP.V5.Stage1.TwoRootNominal
open WP.External WP.V5.Local WP.V5.Local.CutSlot WP.V5.Stage1.TwoRootContraction WP.V5.SourceSlotRealization
variable {n r M k1 k2 : ℕ} (D : MulticurveCutData n r)
  (roots : Fin 2→Fin D.components) (he : PairCutCover.Eligible D M roots)
  (hc : D.ConnectedWithin Finset.univ) (g : ℕ)
  (hEuler : (∑v : Fin D.components,D.genus v)+r+1=g+D.components)
  (hLarge : 2*(M+2)<g)
  (labc : Fin k1≃CarrierSide D (roots 0)) (labd : Fin k2≃CarrierSide D (roots 1))

include he hc hEuler hLarge labc labd in
/-- A genuinely original TWO-root whole-descriptor reconstruction, with
normal source data only. Both roots, every cusp label and every seam germ
are present in a single complete isomorphism. -/
theorem eligible_original_nominal_reconstruction :
    ∃p : SlotPattern (k1+k2),
    ∃gen : Fin (Fintype.card (Vertex p))→ℕ,
    ∃cusps : Fin n→Fin (Fintype.card (Vertex p)),
    ∃e : Fin r≃Fin (Fintype.card (SlotPattern.Edge p)),
    ∃col : Fin n→Fin 2,
    ∃I : D.Isomorphism (nominalTwoCut p gen cusps e (D.genus (roots 0)) (D.genus (roots 1)) col),
      I.vertexEquiv (roots 0)=Fin.castSucc (WP.V5.SourceSlotRealization.root p) ∧
      I.vertexEquiv (roots 1)=Fin.last (Fintype.card (Vertex p)):=by
  have hcd : roots 0≠roots 1:=fun hh=>(by decide : (0 : Fin 2)≠1) (he.1 hh)
  have hE:=eligible_contracted_hasExterior D roots he hc g hEuler hLarge
  have hCover : ∀e : Fin r,∃b : Fin 2,D.edgeVertex (e,b)=roots 0 ∨ D.edgeVertex (e,b)=roots 1:=by
    intro e
    obtain ⟨b,i,hbi⟩:=he.2.2 e
    refine ⟨b,?_⟩
    fin_cases i
    · exact Or.inl hbi
    · exact Or.inr hbi
  exact ⟨twoRootPattern D (roots 0) (roots 1) hcd labc labd hE,
    exists_coloured_nominal_reconstruction D (roots 0) (roots 1) hcd labc labd hE hc hCover⟩

end WP.V5.Stage1.TwoRootNominal
