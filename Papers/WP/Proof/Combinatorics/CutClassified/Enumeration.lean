import Papers.WP.Proof.Combinatorics.CutClassified.Partition

set_option autoImplicit false
noncomputable section
namespace WP.V5.Stage1.CutClassified
open WP.External WP.V5.Stage1.CarrierCut
open scoped BigOperators
variable {n r : ℕ} (D : MulticurveCutData n r)

def capEnumeration (U : Finset (Fin D.components)) :
    Fin ((degreeOneCaps D U).card+(degreeTwoCaps D U).card) ≃
      {v // v ∈ degreeOneCaps D U ∪ degreeTwoCaps D U} :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr
    (CarrierFamily.enumeration D (degreeOneCaps D U))
    (CarrierFamily.enumeration D (degreeTwoCaps D U))).trans
      (Equiv.Finset.union _ _ (one_two_disjoint D U)))

/-- Complete actual outside-vertex enumeration in the source order:
degree-one planar caps, degree-two planar caps, then stable vertices. -/
def sortedEnumeration (U : Finset (Fin D.components)) (hU : U.Nonempty)
    (hc : D.ConnectedWithin Finset.univ) :
    Fin ((degreeOneCaps D U).card+(degreeTwoCaps D U).card+(stableVertices D U).card) ≃
      {v // v ∈ outsideVertices D U} :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr (capEnumeration D U)
    (CarrierFamily.enumeration D (stableVertices D U))).trans
      ((Equiv.Finset.union _ _ (caps_stable_disjoint D U)).trans
        (Finset.equivOfEq (outside_partition D U hU hc))))

lemma capEnumeration_one (U : Finset (Fin D.components)) (i : Fin (degreeOneCaps D U).card) :
    (capEnumeration D U (Fin.castAdd (degreeTwoCaps D U).card i)).val=
      (CarrierFamily.enumeration D (degreeOneCaps D U) i).val := by
  change (Equiv.Finset.union _ _ (one_two_disjoint D U)
    ((Equiv.sumCongr _ _) (finSumFinEquiv.symm (Fin.castAdd _ i)))).val=_
  rw [finSumFinEquiv_symm_apply_castAdd]
  rfl

lemma capEnumeration_two (U : Finset (Fin D.components)) (i : Fin (degreeTwoCaps D U).card) :
    (capEnumeration D U (Fin.natAdd (degreeOneCaps D U).card i)).val=
      (CarrierFamily.enumeration D (degreeTwoCaps D U) i).val := by
  change (Equiv.Finset.union _ _ (one_two_disjoint D U)
    ((Equiv.sumCongr _ _) (finSumFinEquiv.symm (Fin.natAdd _ i)))).val=_
  rw [finSumFinEquiv_symm_apply_natAdd]
  rfl

lemma sortedEnumeration_cap (U : Finset (Fin D.components)) (hU : U.Nonempty)
    (hc : D.ConnectedWithin Finset.univ)
    (i : Fin ((degreeOneCaps D U).card+(degreeTwoCaps D U).card)) :
    (sortedEnumeration D U hU hc (Fin.castAdd (stableVertices D U).card i)).val=
      (capEnumeration D U i).val := by
  change (Finset.equivOfEq (outside_partition D U hU hc)
    (Equiv.Finset.union _ _ (caps_stable_disjoint D U)
      ((Equiv.sumCongr _ _) (finSumFinEquiv.symm (Fin.castAdd _ i))))).val=_
  rw [finSumFinEquiv_symm_apply_castAdd]
  rfl

lemma sortedEnumeration_stable (U : Finset (Fin D.components)) (hU : U.Nonempty)
    (hc : D.ConnectedWithin Finset.univ) (i : Fin (stableVertices D U).card) :
    (sortedEnumeration D U hU hc
      (Fin.natAdd ((degreeOneCaps D U).card+(degreeTwoCaps D U).card) i)).val=
      (CarrierFamily.enumeration D (stableVertices D U) i).val := by
  change (Finset.equivOfEq (outside_partition D U hU hc)
    (Equiv.Finset.union _ _ (caps_stable_disjoint D U)
      ((Equiv.sumCongr _ _) (finSumFinEquiv.symm (Fin.natAdd _ i))))).val=_
  rw [finSumFinEquiv_symm_apply_natAdd]
  rfl

lemma sum_sorted {M : Type*} [AddCommMonoid M] (U : Finset (Fin D.components))
    (hU : U.Nonempty) (hc : D.ConnectedWithin Finset.univ) (f : Fin D.components → M) :
    (∑ i, f (sortedEnumeration D U hU hc i).val)=∑ v ∈ outsideVertices D U, f v := by
  calc
    _ = ∑ v : {v // v ∈ outsideVertices D U}, f v.val :=
      Equiv.sum_comp (sortedEnumeration D U hU hc) (fun v => f v.val)
    _ = _ := by simp only [Finset.sum_coe_sort]

lemma prod_sorted {M : Type*} [CommMonoid M] (U : Finset (Fin D.components))
    (hU : U.Nonempty) (hc : D.ConnectedWithin Finset.univ) (f : Fin D.components → M) :
    (∏ i, f (sortedEnumeration D U hU hc i).val)=∏ v ∈ outsideVertices D U, f v := by
  calc
    _ = ∏ v : {v // v ∈ outsideVertices D U}, f v.val :=
      Equiv.prod_comp (sortedEnumeration D U hU hc) (fun v => f v.val)
    _ = _ := by simp only [Finset.prod_coe_sort]

end WP.V5.Stage1.CutClassified
