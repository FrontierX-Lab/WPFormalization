import Papers.WP.Proof.External.MulticurveCutIsomorphism

/-! Every legitimate all-edge-incident root is retained. Full descriptor
relabeling permutes this entire candidate set, not an arbitrarily chosen root. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.StarOrbitalCut
open WP.External

lemma allIncident_transport {n r:ℕ} {D E:MulticurveCutData n r}
    (a:D.Isomorphism E) (c:Fin D.components)
    (hc:∀e:Fin r,∃b:Fin 2,D.edgeVertex (e,b)=c) :
    ∀e:Fin r,∃b:Fin 2,E.edgeVertex (e,b)=a.vertexEquiv c :=by
  intro e
  obtain ⟨b,hb⟩:=hc e
  exact ⟨if a.flip e then b.rev else b,
    (a.edge_eq e b).symm.trans (congrArg a.vertexEquiv hb)⟩

lemma allIncident_relabel {n r:ℕ} {D:MulticurveCutData n r}
    (a:D.Isomorphism D) (c:Fin D.components) :
    (∀e:Fin r,∃b:Fin 2,D.edgeVertex (e,b)=c) ↔
      ∀e:Fin r,∃b:Fin 2,D.edgeVertex (e,b)=a.vertexEquiv c :=by
  constructor
  · exact allIncident_transport a c
  · intro hs
    have hb:=allIncident_transport a.symm (a.vertexEquiv c) hs
    simpa only [MulticurveCutData.Isomorphism.symm,Equiv.symm_apply_apply] using hb

end WP.V5.StarOrbitalCut
