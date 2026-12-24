import Papers.WP.Proof.Combinatorics.RootedLeading.Classes

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
noncomputable section
open scoped BigOperators Classical
namespace WP.V5.Stage1.LeadingCandidates
open WP.External WP.Critical WP.V5.Stage1.ProfileCover WP.V5.Stage1.ProfileNonleading
open WP.V5.Stage1.CarrierCut
variable {r q : ℕ}

/-- Literal original genus vector with the entire parent genus at one
named ORIGINAL component, not a virtual contracted root. -/
def parentGenus (root : Fin q) (g : ℕ) : Fin q → ℕ := fun i => if i=root then g else 0

lemma parentGenus_sum (root : Fin q) (g : ℕ) : (∑ i, parentGenus root g i)=g := by
  simp [parentGenus]

lemma parentGenus_injective (g : ℕ) (hg : 1 ≤ g) :
    Function.Injective (fun root : Fin q => parentGenus root g) := by
  intro a b he
  by_contra hn
  have hh := congrFun he a
  simp [parentGenus,hn] at hh
  omega

lemma oneCaps_parent_eq (S : CutSkeleton r q) (U : Finset (Fin q))
    (root : Fin q) (g : ℕ) (hg : 1 ≤ g) :
    oneCaps S U (parentGenus root g)=oneCaps S U (parentGenus root 1) := by
  ext i
  unfold oneCaps baseCut CutClassified.degreeOneCaps CutSkeleton.cutData
  simp only [Finset.mem_filter]
  change (i∈Finset.univ\U ∧ parentGenus root g i=0 ∧ slotCount S.emptyCuspData i=1) ↔
    (i∈Finset.univ\U ∧ parentGenus root 1 i=0 ∧ slotCount S.emptyCuspData i=1)
  by_cases hi : i=root
  · simp [parentGenus,hi,Nat.ne_of_gt (by omega : 0<g)]
  · simp [parentGenus,hi]

lemma twoCaps_parent_eq (S : CutSkeleton r q) (U : Finset (Fin q))
    (root : Fin q) (g : ℕ) (hg : 1 ≤ g) :
    twoCaps S U (parentGenus root g)=twoCaps S U (parentGenus root 1) := by
  ext i
  unfold twoCaps baseCut CutClassified.degreeTwoCaps CutSkeleton.cutData
  simp only [Finset.mem_filter]
  change (i∈Finset.univ\U ∧ parentGenus root g i=0 ∧ slotCount S.emptyCuspData i=2) ↔
    (i∈Finset.univ\U ∧ parentGenus root 1 i=0 ∧ slotCount S.emptyCuspData i=2)
  by_cases hi : i=root
  · simp [parentGenus,hi,Nat.ne_of_gt (by omega : 0<g)]
  · simp [parentGenus,hi]

lemma stableOutside_parent_eq (S : CutSkeleton r q) (hS : S.Connected)
    (U : Finset (Fin q)) (hU : U.Nonempty) (root : Fin q) (g : ℕ) (hg : 1 ≤ g) :
    stableOutside S U (parentGenus root g)=stableOutside S U (parentGenus root 1) := by
  ext i
  unfold stableOutside baseCut CutClassified.stableVertices CutSkeleton.cutData
  simp only [Finset.mem_filter]
  change (i∈Finset.univ\U ∧ Stable (parentGenus root g i) (slotCount S.emptyCuspData i)) ↔
    (i∈Finset.univ\U ∧ Stable (parentGenus root 1 i) (slotCount S.emptyCuspData i))
  by_cases ho : i∈Finset.univ\U
  · have hd := outside_slot_positive S.emptyCuspData U hU hS i ho
    by_cases hi : i=root
    · simp only [ho,true_and,parentGenus,ite_eq_left hi]
      unfold Stable
      omega
    · simp only [parentGenus,ite_eq_right hi]
  · simp only [ho,false_and]

/-- The original source leading pattern for a positive parent-genus delta
vector is independent of its genus value. Connectivity supplies positive
outside degree, rather than an extra stable-root-degree assumption. -/
theorem originalLeading_parent_iff (S : CutSkeleton r q) (hS : S.Connected)
    (U : Finset (Fin q)) (hU : U.Nonempty) (h : Fin q → ℕ)
    (root : Fin q) (g : ℕ) (hg : 1 ≤ g) :
    OriginalLeading S U h (parentGenus root g) ↔ OriginalLeading S U h (parentGenus root 1) := by
  unfold OriginalLeading
  rw [oneCaps_parent_eq S U root g hg,twoCaps_parent_eq S U root g hg,
    stableOutside_parent_eq S hS U hU root g hg]

end WP.V5.Stage1.LeadingCandidates
