import Mathlib.Data.Finset.Max

/-! The minimum stack between two contour grid times is the set of
edges whose paired visits surround the entire intervening interval. -/

set_option autoImplicit false

namespace WP.V5.Brownian.BC

/-- An edge is open at an integer time after its entering visit and
through the start of its return visit. -/
def openContourIntervals {E : Type*} (edges : Finset E) (entry exit : E → ℕ) (time : ℕ) :
    Finset E :=
  edges.filter fun e => entry e < time ∧ time ≤ exit e

theorem openContourIntervals_inter_subset {E : Type*} [DecidableEq E] (edges : Finset E)
    (entry exit : E → ℕ) {s u t : ℕ} (hs : s ≤ u) (ht : u ≤ t) :
    openContourIntervals edges entry exit s ∩ openContourIntervals edges entry exit t ⊆
      openContourIntervals edges entry exit u := by
  intro e he
  simp only [Finset.mem_inter, openContourIntervals,Finset.mem_filter] at he ⊢
  exact ⟨he.1.1,he.1.2.1.trans_le hs,ht.trans he.2.2.2⟩

/-- For nested or disjoint contour windows, there is an intervening
grid time with exactly the edges jointly open at the endpoint times. -/
theorem openContourIntervals_grid_minimum {E : Type*} [DecidableEq E] (edges : Finset E)
    (entry exit : E → ℕ)
    (hNested : ∀ e ∈ edges, ∀ f ∈ edges, entry e < entry f → entry f ≤ exit e →
      exit f ≤ exit e) {s t : ℕ} (hst : s ≤ t) :
    ∃ u, s ≤ u ∧ u ≤ t ∧
      openContourIntervals edges entry exit u =
        openContourIntervals edges entry exit s ∩ openContourIntervals edges entry exit t := by
  classical
  let S := openContourIntervals edges entry exit s
  let T := openContourIntervals edges entry exit t
  let A := S \ T
  by_cases hA : A.Nonempty
  · obtain ⟨d, hd, hLast⟩ := Finset.exists_max_image A exit hA
    have hd' := Finset.mem_sdiff.mp hd
    have hdS := Finset.mem_filter.mp hd'.1
    have hdt : exit d < t := by
      by_contra! h
      exact hd'.2 (Finset.mem_filter.mpr ⟨hdS.1,hdS.2.1.trans_le hst,h⟩)
    let u := exit d + 1
    have hs : s ≤ u := hdS.2.2.trans (Nat.le_add_right _ _)
    have ht : u ≤ t := Nat.succ_le_of_lt hdt
    refine ⟨u,hs,ht,Finset.Subset.antisymm ?_ (openContourIntervals_inter_subset _ _ _ hs ht)⟩
    intro e he
    have he' := Finset.mem_filter.mp he
    have hInS : e ∈ S := by
      refine Finset.mem_filter.mpr ⟨he'.1,?_,hs.trans he'.2.2⟩
      by_contra! hBefore
      have hStart : entry d < entry e := hdS.2.1.trans_le hBefore
      have hEntered : entry e ≤ exit d := Nat.lt_succ_iff.mp he'.2.1
      have hEnd := hNested d hdS.1 e he'.1 hStart hEntered
      exact (Nat.not_succ_le_self (exit d)) (he'.2.2.trans hEnd)
    have hInT : e ∈ T := by
      by_contra hNot
      have hCut : e ∈ A := Finset.mem_sdiff.mpr ⟨hInS,hNot⟩
      exact (Nat.not_succ_le_self (exit d)) (he'.2.2.trans (hLast e hCut))
    exact Finset.mem_inter.mpr ⟨hInS,hInT⟩
  · refine ⟨s,le_rfl,hst,Finset.Subset.antisymm ?_ (openContourIntervals_inter_subset _ _ _ le_rfl hst)⟩
    intro e he
    refine Finset.mem_inter.mpr ⟨he,?_⟩
    by_contra h
    exact hA ⟨e,Finset.mem_sdiff.mpr ⟨he,h⟩⟩

end WP.V5.Brownian.BC
