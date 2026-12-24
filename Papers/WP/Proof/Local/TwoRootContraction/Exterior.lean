import Papers.WP.Proof.Local.TwoRootContraction.Sides
import Papers.WP.Proof.Local.TwoRootSlots.Bounds

/-! The auxiliary total-slot pattern has genuine exterior sides at the
original source large-genus threshold. No desired exterior field is added. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
open scoped Classical BigOperators
namespace WP.V5.Stage1.TwoRootContraction
open WP.External WP.V5.Local.CutSlot WP.V5.SlotQuotient

/-- A proper nonempty vertex subset in the original connected finite cut
has an actual physical halfedge leaving it. -/
theorem connected_subset_outgoing_side {n r : ℕ} (D : MulticurveCutData n r)
    (hc : D.ConnectedWithin Finset.univ) (U : Finset (Fin D.components)) (hU : U.Nonempty)
    (v : Fin D.components) (hv : v∉U) :
    ∃s : Fin r×Fin 2,D.edgeVertex s∈U ∧ D.edgeVertex (s.1,s.2.rev)∉U:=by
  by_contra hNo
  have hClosed (s : Fin r×Fin 2) (hs : D.edgeVertex s∈U) :
      D.edgeVertex (s.1,s.2.rev)∈U:=by
    by_contra ho
    exact hNo ⟨s,hs,ho⟩
  obtain ⟨c,hcU⟩:=hU
  have hReach (w : Fin D.components) (hp : Relation.ReflTransGen (D.AdjacentWithin Finset.univ) c w) : w∈U:=by
    induction hp with
    | refl=>exact hcU
    | tail _hp ha ih=>
      obtain ⟨_hu,_hw,e,he|he⟩:=ha
      · have hs : D.edgeVertex (e,0)∈U:=he.1.symm ▸ ih
        have ht:=hClosed (e,0) hs
        simpa only [show (0 : Fin 2).rev=1 from rfl,he.2] using ht
      · have hs : D.edgeVertex (e,1)∈U:=he.1.symm ▸ ih
        have ht:=hClosed (e,1) hs
        simpa only [show (1 : Fin 2).rev=0 from rfl,he.2] using ht
  exact hv (hReach v (hc.2 c (Finset.mem_univ _) v (Finset.mem_univ _)))

/-- A true original exterior vertex supplies a side of the AUXILIARY
root whose other endpoint is STILL exterior after contraction. -/
theorem contracted_hasExterior_of_outside {n r : ℕ} (D : MulticurveCutData n r)
    (c d : Fin D.components) (hcd : c≠d) (hc : D.ConnectedWithin Finset.univ)
    (v : Fin D.components) (hvc : v≠c) (hvd : v≠d) :
    HasExterior (contractedCut D c d hcd) (contractedRoot D c d hcd):=by
  obtain ⟨s,hs,ho⟩:=connected_subset_outgoing_side D hc {c,d} ⟨c,by simp⟩ v (by simp [hvc,hvd])
  have hside : (contractedCut D c d hcd).edgeVertex s=contractedRoot D c d hcd:=by
    exact (contractVertex_eq_root_iff D c d hcd _).mpr (by simpa using hs)
  refine ⟨⟨s,hside⟩,?_⟩
  intro hh
  have hm:=(contractVertex_eq_root_iff D c d hcd _).mp hh
  exact ho (by simpa using hm)

/-- Actual eligible ordered roots plus the original Euler identity and
large-genus threshold produce the exact normal pattern hypothesis. -/
theorem eligible_contracted_hasExterior {n r M : ℕ} (D : MulticurveCutData n r)
    (roots : Fin 2→Fin D.components) (he : PairCutCover.Eligible D M roots)
    (hc : D.ConnectedWithin Finset.univ) (g : ℕ)
    (hEuler : (∑v : Fin D.components,D.genus v)+r+1=g+D.components)
    (hLarge : 2*(M+2)<g) :
    HasExterior (contractedCut D (roots 0) (roots 1)
      (fun hh=>(by decide : (0 : Fin 2)≠1) (he.1 hh)))
      (contractedRoot D (roots 0) (roots 1)
        (fun hh=>(by decide : (0 : Fin 2)≠1) (he.1 hh))):=by
  obtain ⟨v,hvc,hvd,_hpos⟩:=PairSlots.eligible_pair_outside_positive_genus D roots he g hEuler hLarge
  exact contracted_hasExterior_of_outside D (roots 0) (roots 1) _ hc v hvc hvd

end WP.V5.Stage1.TwoRootContraction
