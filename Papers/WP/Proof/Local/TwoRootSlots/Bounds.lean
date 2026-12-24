import Papers.WP.Proof.Local.TwoRootSlots.Observable

noncomputable section
set_option autoImplicit false
namespace WP.V5.Stage1.PairSlots
open WP.External WP.V5.Stage1.CarrierCut
open scoped Classical BigOperators

/-- Actual edge-slot conservation and the TWO individual caps bound the
selected genus PLUS the entire original edge order, including seams/loops. -/
theorem eligible_pair_genus_add_edges_le {n r M : ℕ} (D : MulticurveCutData n r)
    (roots : Fin 2→Fin D.components) (he : PairCutCover.Eligible D M roots) :
    D.genus (roots 0)+D.genus (roots 1)+r≤2*(M+2):=by
  let U : Finset (Fin D.components):=Finset.univ.image roots
  have hCover : ∀e : Fin r,D.edgeVertex (e,0)∈U ∨ D.edgeVertex (e,1)∈U:=by
    intro e
    obtain ⟨b,i,hbi⟩:=he.2.2 e
    have hi : roots i∈U:=Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
    fin_cases b
    · exact Or.inl (hbi ▸ hi)
    · exact Or.inr (hbi ▸ hi)
  have hSum : carrierSlots D U=slotCount D (roots 0)+slotCount D (roots 1):=by
    rw [carrierSlots_eq_sum]
    have hh : (∑v∈U,slotCount D v)=∑i : Fin 2,slotCount D (roots i):=
      Finset.sum_image (fun a _ha b _hb hab=>he.1 hab)
    exact hh.trans (Fin.sum_univ_two _)
  have hE:=carrierSlots_eq_edges_add_internal D U hCover
  have hB0:=he.2.1 0
  have hB1:=he.2.1 1
  have hC0:=boundaryCount_eq D (roots 0)
  have hC1:=boundaryCount_eq D (roots 1)
  omega

/-- At large genus an eligible TWO-root actual cut has a genuine positive-
genus component outside BOTH roots. In particular the actual exterior cannot
be empty; it is not supplied as an extra w>0 or genus-allocation field. -/
theorem eligible_pair_outside_positive_genus {n r M : ℕ} (D : MulticurveCutData n r)
    (roots : Fin 2→Fin D.components) (he : PairCutCover.Eligible D M roots) (g : ℕ)
    (hEuler : (∑v : Fin D.components,D.genus v)+r+1=g+D.components)
    (hLarge : 2*(M+2)<g) :
    ∃v : Fin D.components,v≠roots 0 ∧ v≠roots 1 ∧ 0<D.genus v:=by
  by_contra hNo
  let U : Finset (Fin D.components):=Finset.univ.image roots
  have hZero (v : Fin D.components) (hv : v∉U) : D.genus v=0:=by
    apply Nat.eq_zero_of_not_pos
    intro hp
    apply hNo
    refine ⟨v,?_,?_,hp⟩
    · intro hh
      exact hv (Finset.mem_image.mpr ⟨0,Finset.mem_univ _,hh.symm⟩)
    · intro hh
      exact hv (Finset.mem_image.mpr ⟨1,Finset.mem_univ _,hh.symm⟩)
  have hSum : (∑v : Fin D.components,D.genus v)=D.genus (roots 0)+D.genus (roots 1):=by
    calc
      _=∑v∈U,D.genus v:=
        (Finset.sum_subset (Finset.subset_univ U) (fun v _hv hn=>hZero v hn)).symm
      _=∑i : Fin 2,D.genus (roots i):=Finset.sum_image (fun a _ha b _hb hab=>he.1 hab)
      _=_:=Fin.sum_univ_two _
  have hBound:=eligible_pair_genus_add_edges_le D roots he
  have hCard : 2≤D.components:=by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective roots he.1
  omega

end WP.V5.Stage1.PairSlots
