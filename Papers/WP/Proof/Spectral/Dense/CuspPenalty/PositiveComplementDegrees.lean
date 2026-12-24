import Papers.WP.Proof.Spectral.Dense.CuspPenalty.OrderedPenaltySectorBound
import Mathlib.Combinatorics.Enumerative.Composition

/-! The literal choices of positive complement cuff counts with the
original total r, and their exact genus sums in (R.14). -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Classical BigOperators

namespace WP.V5.DenseGeometry
open WP WP.External WP.RandomGeometry OrderedRootedAllocations

def positiveComplementDegrees (l v w r : ℕ) : Finset (Fin w → Fin (r+1)) :=
  Finset.univ.filter (fun p => (∀ j, 1 ≤ (p j).val) ∧ l+2*v+∑ j,(p j).val=r)

/-- The complement's positive ordered cuff counts are compositions of
its remaining physical rank. The bound is independent of its genera. -/
theorem positive_complement_degrees_card (l v w r : ℕ) :
    (positiveComplementDegrees l v w r).card ≤ 2^r := by
  let S := positiveComplementDegrees l v w r
  let code (p : S) : Composition (r-l-2*v) :=
    ⟨List.ofFn (fun j => (p.val j).val), by
        intro a ha
        obtain ⟨j,hj⟩ := List.mem_ofFn.mp ha
        have hp := (Finset.mem_filter.mp p.property).2.1 j
        omega,
      by
        rw [List.sum_ofFn]
        have hp := (Finset.mem_filter.mp p.property).2.2
        omega⟩
  have hc : Function.Injective code := by
    intro p q he
    apply Subtype.ext
    funext j
    apply Fin.ext
    exact congrFun (List.ofFn_injective (congrArg Composition.blocks he)) j
  have hcard := Fintype.card_le_of_injective code hc
  rw [Fintype.card_coe, composition_card] at hcard
  exact hcard.trans (Nat.pow_le_pow_right (by decide) (by omega))

universe u v
variable {P : PsiTheory}

def orderedPenaltyDegreeGenusVolume (G : WeilPeterssonGeometry.{u,v} P)
    (g n h l v₀ w : ℕ) (p : Fin w → ℕ) (θ : ℝ) : ℝ :=
  ∑ q : Fin w → Fin (g+1),
    if (∀ j, 1 ≤ complexity (q j).val (p j)) ∧
      g+l+v₀+w=h+(∑ j,(q j).val)+(l+2*v₀+∑ j,p j) then
      actualOrderedPenaltyZeroVolumeFactor P G g n h l v₀ w p (fun j => (q j).val) θ
    else 0

/-- Reorder the original finite volume sum by the literal positive
ordered cuff-count compositions at the given physical rank. -/
theorem ordered_penalty_sector_sum_degree_genus (G : WeilPeterssonGeometry.{u,v} P)
    (g n r h l v₀ w : ℕ) (θ : ℝ) :
    orderedPenaltySectorVolume G g n r h l v₀ w θ =
      ∑ p ∈ positiveComplementDegrees l v₀ w r,
        orderedPenaltyDegreeGenusVolume G g n h l v₀ w (fun j => (p j).val) θ := by
  unfold orderedPenaltySectorVolume positiveComplementDegrees
  rw [Finset.sum_comm,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p _
  by_cases hp : (∀ j, 1 ≤ (p j).val) ∧ l+2*v₀+∑ j,(p j).val=r
  · rw [ite_eq_left hp]
    unfold orderedPenaltyDegreeGenusVolume
    apply Finset.sum_congr rfl
    intro q _
    have hs : AllowedShape g r h l v₀ w (fun j => (p j).val) (fun j => (q j).val) ↔
        (∀ j, 1 ≤ complexity (q j).val (p j).val) ∧
          g+l+v₀+w=h+(∑ j,(q j).val)+(l+2*v₀+∑ j,(p j).val) := by
      constructor
      · intro ha
        rw [hp.2]
        exact ⟨fun j => (ha.1 j).2,ha.2.1⟩
      · intro ha
        rw [hp.2] at ha
        exact ⟨fun j => ⟨hp.1 j,ha.1 j⟩,ha.2,hp.2⟩
    by_cases hq : AllowedShape g r h l v₀ w (fun j => (p j).val) (fun j => (q j).val)
    · rw [ite_eq_left hq,ite_eq_left (hs.mp hq)]
    · rw [ite_eq_right hq,ite_eq_right (mt hs.mpr hq)]
  · rw [ite_eq_right hp]
    apply Finset.sum_eq_zero
    intro q _
    apply ite_eq_right
    intro ha
    exact hp ⟨fun j => (ha.1 j).1,ha.2.2⟩

end WP.V5.DenseGeometry
