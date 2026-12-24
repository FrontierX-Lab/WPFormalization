import Papers.WP.Proof.Combinatorics.CutClassified.Enumeration
import Papers.WP.Proof.Coefficients.V5ClassifiedCoefficient.Enumeration
import Papers.WP.Proof.Coefficients.V5GraphCoefficient.SourceEuler

set_option autoImplicit false
noncomputable section
namespace WP.V5.Stage1.CutClassified
open WP.External WP.V5.Stage1.CarrierCut WP.V5.Stage1.ClassifiedCoefficient
open WP.V5.Stage1.GraphCoefficient WP.V5.Stage1.ActualBoundaryGraph
open scoped BigOperators
variable {n r : ℕ} (D : MulticurveCutData n r)

def sortedGenus (U : Finset (Fin D.components)) (hU : U.Nonempty)
    (hc : D.ConnectedWithin Finset.univ) :
    Fin ((degreeOneCaps D U).card+(degreeTwoCaps D U).card+(stableVertices D U).card) → ℕ :=
  fun i => D.genus (sortedEnumeration D U hU hc i).val

def sortedCusps (U : Finset (Fin D.components)) (hU : U.Nonempty)
    (hc : D.ConnectedWithin Finset.univ) :
    Fin ((degreeOneCaps D U).card+(degreeTwoCaps D U).card+(stableVertices D U).card) → ℕ :=
  fun i => cuspCount D (sortedEnumeration D U hU hc i).val

def stableDegrees (U : Finset (Fin D.components)) : Fin (stableVertices D U).card → ℕ :=
  CarrierFamily.slots D (stableVertices D U)

lemma stableDegrees_positive (U : Finset (Fin D.components)) (hU : U.Nonempty)
    (hc : D.ConnectedWithin Finset.univ) : ∀ i, 1 ≤ stableDegrees D U i := by
  intro i
  have hv := (Finset.mem_filter.mp (CarrierFamily.enumeration D (stableVertices D U) i).property).1
  exact outside_slot_positive D U hU hc _ hv

lemma caps_genus_zero (U : Finset (Fin D.components))
    (i : Fin ((degreeOneCaps D U).card+(degreeTwoCaps D U).card)) :
    D.genus (capEnumeration D U i).val=0 := by
  have hi := (capEnumeration D U i).property
  rcases Finset.mem_union.mp hi with h1 | h2
  · exact (Finset.mem_filter.mp h1).2.1
  · exact (Finset.mem_filter.mp h2).2.1

lemma sorted_caps_genus_zero (U : Finset (Fin D.components)) (hU : U.Nonempty)
    (hc : D.ConnectedWithin Finset.univ)
    (i : Fin ((degreeOneCaps D U).card+(degreeTwoCaps D U).card)) :
    sortedGenus D U hU hc (Fin.castAdd (stableVertices D U).card i)=0 := by
  unfold sortedGenus
  rw [sortedEnumeration_cap]
  exact caps_genus_zero D U i

lemma sorted_stable (U : Finset (Fin D.components)) (hU : U.Nonempty)
    (hc : D.ConnectedWithin Finset.univ) (i : Fin (stableVertices D U).card) :
    Stable (sortedGenus D U hU hc
      (Fin.natAdd ((degreeOneCaps D U).card+(degreeTwoCaps D U).card) i)) (stableDegrees D U i) := by
  unfold sortedGenus
  rw [sortedEnumeration_stable]
  exact (Finset.mem_filter.mp (CarrierFamily.enumeration D (stableVertices D U) i).property).2

/-- The ACTUAL sorted outside genus vector belongs to the COMPLETE source
allocation set. Connectedness/Euler produce the natural deficit; no genus
membership, outside-genus bound or allocation witness is supplied. -/
theorem actual_genus_mem_joinedAllocations (U : Finset (Fin D.components)) (hU : U.Nonempty)
    (hc : D.ConnectedWithin Finset.univ) (g : ℕ)
    (hEuler : (∑ v, D.genus v)+r+1=g+D.components)
    (hCover : ∀ e : Fin r, D.edgeVertex (e,0) ∈ U ∨ D.edgeVertex (e,1) ∈ U) :
    sortedGenus D U hU hc ∈ joinedAllocations
      ((degreeOneCaps D U).card+(degreeTwoCaps D U).card) (stableVertices D U).card
      (g-fixedGraphGenusDeficit (∑ v ∈ U, D.genus v) (carrierSlots D U) (D.internalEdges U).card
        ((degreeOneCaps D U).card+(degreeTwoCaps D U).card+(stableVertices D U).card) U.card)
      (stableDegrees D U) := by
  apply (joinedAllocations_exact _ _ _ _ _).mpr
  refine ⟨sorted_caps_genus_zero D U hU hc,?_,sorted_stable D U hU hc⟩
  have hs := sum_sorted D U hU hc D.genus
  change (∑ i, sortedGenus D U hU hc i)=_ at hs
  rw [hs]
  have hd := outside_genus_add_deficit D U g hc hEuler hCover
  rw [fixedGraphGenusDeficit,outside_partition_card D U hU hc]
  omega

lemma actual_cusp_sum (U : Finset (Fin D.components)) (hU : U.Nonempty)
    (hc : D.ConnectedWithin Finset.univ) :
    (∑ i, sortedCusps D U hU hc i)=n-(D.cuspSet U).card := by
  unfold sortedCusps
  rw [sum_sorted]
  exact outside_cusps D U

end WP.V5.Stage1.CutClassified
