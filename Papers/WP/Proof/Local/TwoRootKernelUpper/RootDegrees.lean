import Papers.WP.Proof.Local.TwoRootPositiveSource.RootCaps

/-! Each actual eligible ordered root pair belongs to exactly ONE pair of
finite physical-slot degrees. The root degree bounds are derived from the
original boundary caps, not supplied as a counting result. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
open scoped Classical ENNReal BigOperators
namespace WP.V5.Stage1.PairKernelUpper
open WP.External WP.V5.Local.CutSlot WP.V5.BoundaryRelabelProposal.Actual
variable {n r M : ℕ} (D : MulticurveCutData n r)
  (rho : Fin 2→Fin D.components) (he : WP.V5.Stage1.PairCutCover.Eligible D M rho)

include he in
/-- Every actual slot degree is inside the original finite root box. -/
theorem eligible_root_side_card_le (i : Fin 2) :
    Fintype.card (CarrierSide D (rho i))≤M+2:=by
  let L : Fin (Fintype.card (CarrierSide D (rho i)))≃CarrierSide D (rho i):=
    (Fintype.equivFin _).symm
  have hs : cuspCount D (rho i)+Fintype.card (CarrierSide D (rho i))=D.boundaryCount (rho i):=by
    simpa only [Fintype.card_fin] using Fintype.card_congr (cuspFirstOrdering D (rho i) L)
  have hc:=he.2.1 i
  omega

include he in
/-- The exact fixed-degree partition of a true root pair has total weight
one. The TWO root degree indices remain independently ordered. -/
theorem eligible_degree_partition (value : ℝ≥0∞) :
    (∑k1∈Finset.range (M+3),∑k2∈Finset.range (M+3),
      if Fintype.card (CarrierSide D (rho 0))=k1 ∧
        Fintype.card (CarrierSide D (rho 1))=k2 then value else 0)=value:=by
  have h0:=eligible_root_side_card_le D rho he 0
  have h1:=eligible_root_side_card_le D rho he 1
  have heq (k1 : ℕ) :
      (∑k2∈Finset.range (M+3),if Fintype.card (CarrierSide D (rho 0))=k1 ∧
        Fintype.card (CarrierSide D (rho 1))=k2 then value else 0)=
        if Fintype.card (CarrierSide D (rho 0))=k1 then value else 0:=by
    by_cases hk : Fintype.card (CarrierSide D (rho 0))=k1
    · simp only [hk,true_and,ite_true]
      rw [Finset.sum_eq_single (Fintype.card (CarrierSide D (rho 1)))]
      · simp
      · intro k2 _hk2 hne
        simp only [ite_eq_right hne.symm]
      · intro hn
        exact False.elim (hn (Finset.mem_range.mpr (by omega)))
    · simp only [hk,false_and,ite_false,Finset.sum_const_zero]
  simp_rw [heq]
  rw [Finset.sum_eq_single (Fintype.card (CarrierSide D (rho 0)))]
  · simp
  · intro k1 _hk1 hne
    simp only [ite_eq_right hne.symm]
  · intro hn
    exact False.elim (hn (Finset.mem_range.mpr (by omega)))

end WP.V5.Stage1.PairKernelUpper
