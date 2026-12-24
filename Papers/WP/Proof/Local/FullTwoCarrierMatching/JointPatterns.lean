import Papers.WP.Proof.Local.FullTwoCarrierMatching.FullPatterns
import Papers.WP.Proof.Local.TwoRootContraction.Pattern

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Classical BigOperators
namespace WP.V5.Stage1.FullJointMatching
open WP.External WP.V5.Local WP.V5.Local.CutSlot WP.V5.SourceUnbox WP.V5.SlotQuotient
open WP.V5.Stage1.TwoRootContraction
variable {n r k1 k2:ℕ}(D:MulticurveCutData n r)(c d:Fin D.components)(hcd:c≠d)
 (L:Fin k1≃CarrierSide D c)(Q:Fin k2≃CarrierSide D d)

def completeJointPattern:FullSlotPattern (k1+k2):=
  completePattern (contractedCut D c d hcd) (contractedRoot D c d hcd) (combinedLab D c d hcd L Q)

/-- On the original exterior branch this is literally the same actual
pattern in the same full inventory, with the same pairs and outside blocks. -/
theorem completeJointPattern_of_exterior
    (he:HasExterior (contractedCut D c d hcd) (contractedRoot D c d hcd)):
    completeJointPattern D c d hcd L Q=
      FullSlotPattern.ofExterior (twoRootPattern D c d hcd L Q he) := by
  exact completePattern_of_exterior _ _ _ (lab_exterior _ _ he _)

/-- Empty exterior is a genuine finite two-component cut, not an assumed
zero contribution. Every original vertex is one of the two ordered roots. -/
theorem no_exterior_vertices (hc:D.ConnectedWithin Finset.univ)
    (hEmpty:(completeJointPattern D c d hcd L Q).blocks=∅)(v:Fin D.components):
    v=c∨v=d := by
  by_cases hvc:v=c
  · exact Or.inl hvc
  by_cases hvd:v=d
  · exact Or.inr hvd
  have he:=contracted_hasExterior_of_outside D c d hcd hc v hvc hvd
  have hLab:=lab_exterior _ _ he (combinedLab D c d hcd L Q)
  have hNB:=(completePattern_exterior_iff _ _ _).mpr hLab
  change (completeJointPattern D c d hcd L Q).blocks.Nonempty at hNB
  rw [hEmpty] at hNB
  exact False.elim (Finset.not_nonempty_empty hNB)

/-- Exact component count of the missing b=0 branch, with no large-genus
or source-bound assumption. -/
theorem no_exterior_components_eq_two (hc:D.ConnectedWithin Finset.univ)
    (hEmpty:(completeJointPattern D c d hcd L Q).blocks=∅):D.components=2 := by
  have hsub:(Finset.univ:Finset (Fin D.components))⊆{c,d}:=by
    intro v _hv
    simpa only [Finset.mem_insert,Finset.mem_singleton] using
      no_exterior_vertices D c d hcd L Q hc hEmpty v
  have hle:D.components≤2:=by
    calc
      _=(Finset.univ:Finset (Fin D.components)).card:=by simp only [Finset.card_univ,Fintype.card_fin]
      _≤({c,d}:Finset (Fin D.components)).card:=Finset.card_le_card hsub
      _=2:=Finset.card_pair hcd
  have hge:2≤D.components:=by
    simpa only [Finset.card_pair hcd,Finset.card_univ,Fintype.card_fin] using
      Finset.card_le_card (Finset.subset_univ ({c,d}:Finset (Fin D.components)))
  exact Nat.le_antisymm hle hge

/-- The original finite Euler equation of b=0, retaining the actual two
root genera and physical edge count. It is not discarded as a priori zero. -/
theorem no_exterior_euler (hc:D.ConnectedWithin Finset.univ)
    (hEmpty:(completeJointPattern D c d hcd L Q).blocks=∅)(g:ℕ)
    (hEuler:(∑v:Fin D.components,D.genus v)+r+1=g+D.components):
    D.genus c+D.genus d+r+1=g+2 := by
  have hUniv:(Finset.univ:Finset (Fin D.components))={c,d}:=by
    ext v
    simp only [Finset.mem_univ,Finset.mem_insert,Finset.mem_singleton,true_iff]
    exact no_exterior_vertices D c d hcd L Q hc hEmpty v
  have hSum:(∑v:Fin D.components,D.genus v)=D.genus c+D.genus d:=by
    rw [hUniv,Finset.sum_pair hcd]
  rw [hSum,no_exterior_components_eq_two D c d hcd L Q hc hEmpty] at hEuler
  exact hEuler

end WP.V5.Stage1.FullJointMatching
