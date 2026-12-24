import Papers.WP.Proof.Local.PairCutCover.Data

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace WP.V5.Stage1.PairCutCover
open WP.External WP.Critical WP.V5.Stage1.CarrierCut
open scoped Classical BigOperators

/-- Individual root caps and real edge-slot conservation bound the ENTIRE
original cut order, including internal loops and root-to-root seams. -/
theorem eligible_edge_bound {n r M : ℕ} (D : MulticurveCutData n r)
    (roots : Fin 2→Fin D.components) (he : Eligible D M roots) : r≤2*(M+2) := by
  classical
  let U : Finset (Fin D.components) :=Finset.univ.image roots
  have hCover : ∀e : Fin r,D.edgeVertex (e,0)∈U ∨ D.edgeVertex (e,1)∈U :=by
    intro e
    obtain ⟨b,i,hbi⟩:=he.2.2 e
    have hi:roots i∈U:=Finset.mem_image.mpr ⟨i,Finset.mem_univ i,rfl⟩
    fin_cases b
    · exact Or.inl (hbi ▸ hi)
    · exact Or.inr (hbi ▸ hi)
  have hc:=carrierSlots_eq_edges_add_internal D U hCover
  have hs:carrierSlots D U=∑i : Fin 2,slotCount D (roots i):=by
    rw [carrierSlots_eq_sum]
    exact Finset.sum_image (fun a _ b _ hab=>he.1 hab)
  have hb (i : Fin 2):slotCount D (roots i)≤M+2:=by
    have hh:=boundaryCount_eq D (roots i)
    have hp:=he.2.1 i
    omega
  have hh:carrierSlots D U≤2*(M+2):=by
    rw [hs]
    calc
      _ ≤ ∑_i : Fin 2,(M+2) :=Finset.sum_le_sum (fun i _=>hb i)
      _ = _ :=by simp
  omega

/-- No g,n-dependent component-pool size is used. Connectedness of the
original finite graph gives this fixed finite template range. -/
theorem eligible_component_bound {n r M : ℕ} (D : MulticurveCutData n r)
    (roots : Fin 2→Fin D.components) (he : Eligible D M roots)
    (hc : D.ConnectedWithin Finset.univ) : D.components≤2*(M+2)+1 :=by
  have hr:=eligible_edge_bound D roots he
  have hq:=connected_components_le D hc
  omega

end WP.V5.Stage1.PairCutCover
