import Papers.WP.Proof.Combinatorics.ProfileAggregate.Exponent

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
noncomputable section
open scoped BigOperators Classical
namespace WP.V5.Stage1.ProfileNonleading
open WP.External WP.Critical WP.V5.Stage1.RootedGenus WP.V5.Stage1.RootedProfile
open WP.V5.Stage1.ProfileCover WP.V5.Stage1.CarrierCut WP.V5.Stage1.ActualBoundaryGraph
variable {r q : ℕ}

/-- Literal ORIGINAL outside genus-zero vertices of a prescribed degree. -/
def capSet (S : CutSkeleton r q) (U : Finset (Fin q)) (a : Fin q → ℕ) (t : ℕ) : Finset (Fin q) :=
  (Finset.univ\U).filter (fun i => a i=0 ∧ S.degree i=t)

lemma oneCaps_eq_capSet (S : CutSkeleton r q) (U : Finset (Fin q)) (a : Fin q → ℕ) :
    oneCaps S U a=capSet S U a 1 := by
  ext i
  unfold oneCaps CutClassified.degreeOneCaps capSet outsideVertices baseCut CutSkeleton.cutData
  simp only [Finset.mem_filter]
  have hd := degree_eq_base_slots S a i
  dsimp only [baseCut,CutSkeleton.cutData] at hd
  rw [←hd]

lemma twoCaps_eq_capSet (S : CutSkeleton r q) (U : Finset (Fin q)) (a : Fin q → ℕ) :
    twoCaps S U a=capSet S U a 2 := by
  ext i
  unfold twoCaps CutClassified.degreeTwoCaps capSet outsideVertices baseCut CutSkeleton.cutData
  simp only [Finset.mem_filter]
  have hd := degree_eq_base_slots S a i
  dsimp only [baseCut,CutSkeleton.cutData] at hd
  rw [←hd]

def orderedIndicator {b w : ℕ} (S : CutSkeleton r q) (U : Finset (Fin q)) (a : Fin q → ℕ)
    (e : Fin (Finset.univ\U).card ≃ Fin (b+w)) (t : ℕ) (i : Fin (b+w)) : ℕ :=
  if outsideGenus U a (e.symm i)=0 ∧ orderedDegrees S U e i=t then 1 else 0

lemma capSet_card_ordered {b w : ℕ} (S : CutSkeleton r q) (U : Finset (Fin q)) (a : Fin q → ℕ)
    (e : Fin (Finset.univ\U).card ≃ Fin (b+w)) (t : ℕ) :
    (capSet S U a t).card=∑ i, orderedIndicator S U a e t i := by
  calc
    _ = ∑ i∈Finset.univ\U, if a i=0 ∧ S.degree i=t then 1 else 0 := by
      rw [capSet,Finset.card_eq_sum_ones,Finset.sum_filter]
    _ = ∑ j : Fin (Finset.univ\U).card,
        if outsideGenus U a j=0 ∧ outsideDegrees S U j=t then 1 else 0 :=
      (sum_outside U (fun i => if a i=0 ∧ S.degree i=t then 1 else 0)).symm
    _ = _ := (Equiv.sum_comp e.symm (fun j =>
      if outsideGenus U a j=0 ∧ outsideDegrees S U j=t then 1 else 0)).symm

/-- A valid complete source profile determines the exact ORIGINAL planar
cap count. The profile classification is derived from actual degree/genus
indicators; no count invariance or isomorphism result is a premise. -/
theorem cap_count_in_profile (S : CutSkeleton r q) (U : Finset (Fin q)) (a : Fin q → ℕ)
    (p : ProfileIndex (Finset.univ\U).card) (hp : ProfileIndex.Valid S U p)
    (N : ℕ) (hA : outsideGenus U a∈actualProfileAllocations S U p.order N)
    (t : ℕ) (ht : t=1 ∨ t=2) : (capSet S U a t).card=if t=1 then p.one else p.two := by
  have hpr := (actualProfileAllocations_exact S U p.order N (outsideGenus U a)).mp hA
  have hq : capDegreesOf S U p.order=capDegrees p.one p.two := hp
  have hleft1 (i : Fin p.one) :
      orderedIndicator S U a p.order t (Fin.castAdd p.stable (Fin.castAdd p.two i))=(if 1=t then 1 else 0) := by
    have hz := hpr.1 (Fin.castAdd p.two i)
    have hd : orderedDegrees S U p.order (Fin.castAdd p.stable (Fin.castAdd p.two i))=1 := by
      simpa only [capDegreesOf,capDegrees,Fin.append_left] using congrFun hq (Fin.castAdd p.two i)
    unfold orderedIndicator
    rw [hz,hd]
    simp
  have hleft2 (i : Fin p.two) :
      orderedIndicator S U a p.order t (Fin.castAdd p.stable (Fin.natAdd p.one i))=(if 2=t then 1 else 0) := by
    have hz := hpr.1 (Fin.natAdd p.one i)
    have hd : orderedDegrees S U p.order (Fin.castAdd p.stable (Fin.natAdd p.one i))=2 := by
      simpa only [capDegreesOf,capDegrees,Fin.append_right] using congrFun hq (Fin.natAdd p.one i)
    unfold orderedIndicator
    rw [hz,hd]
    simp
  have hright (i : Fin p.stable) : orderedIndicator S U a p.order t (Fin.natAdd (p.one+p.two) i)=0 := by
    have hs := hpr.2.2 i
    change Stable (outsideGenus U a (p.order.symm (Fin.natAdd (p.one+p.two) i)))
      (orderedDegrees S U p.order (Fin.natAdd (p.one+p.two) i)) at hs
    unfold orderedIndicator
    apply ite_eq_right
    intro hh
    unfold Stable at hs
    omega
  rw [capSet_card_ordered S U a p.order t,Fin.sum_univ_add,Fin.sum_univ_add]
  simp only [hleft1,hleft2,hright,Finset.sum_const_zero,add_zero,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id]
  rcases ht with rfl | rfl <;> norm_num

/-- Every valid source ordering of one ORIGINAL genus vector has the SAME
actual one-cap/two-cap/stable counts. It cannot classify the same original
class as leading and nonleading by changing an exterior enumeration. -/
theorem profile_counts_match (S : CutSkeleton r q) (hS : S.Connected)
    (U : Finset (Fin q)) (hU : U.Nonempty) (a : Fin q → ℕ)
    (p : ProfileIndex (Finset.univ\U).card) (hp : ProfileIndex.Valid S U p)
    (N : ℕ) (hA : outsideGenus U a∈actualProfileAllocations S U p.order N) :
    (oneCaps S U a).card=p.one ∧ (twoCaps S U a).card=p.two ∧ (stableOutside S U a).card=p.stable := by
  have h1 : (oneCaps S U a).card=p.one := by
    rw [oneCaps_eq_capSet]
    simpa only [ite_true] using cap_count_in_profile S U a p hp N hA 1 (Or.inl rfl)
  have h2 : (twoCaps S U a).card=p.two := by
    rw [twoCaps_eq_capSet]
    simpa only [show ¬(2 : ℕ)=1 by omega,ite_false] using cap_count_in_profile S U a p hp N hA 2 (Or.inr rfl)
  have hc := actual_profile_counts S U a hU hS
  have he : (Finset.univ\U).card=p.one+p.two+p.stable := by
    simpa only [Fintype.card_fin] using Fintype.card_congr p.order
  exact ⟨h1,h2,by omega⟩

end WP.V5.Stage1.ProfileNonleading
