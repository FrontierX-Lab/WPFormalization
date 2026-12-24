import Papers.WP.Proof.Coefficients.V5ClassifiedCoefficient.JoinedData

set_option autoImplicit false
noncomputable section
namespace WP.V5.Stage1.ClassifiedCoefficient
open WP.V5.Stage1.ActualBoundaryGraph WP.V5.Stage1.StableGenusGamma
open scoped BigOperators

/-- The finite encoding includes every natural genus vector satisfying the
source constraints; no hidden upper-bound restriction loses an allocation. -/
lemma stableNatAllocations_exact (w N : ℕ) (p a : Fin w → ℕ) :
    a ∈ stableNatAllocations w N p ↔ (∑ i, a i) = N ∧ ∀ i, Stable (a i) (p i) := by
  constructor
  · intro ha
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp ha
    simpa only [natGenus] using (mem_stableGenusAllocations w N p r).mp hr
  · rintro ⟨hsum,hstable⟩
    have hai (i : Fin w) : a i ≤ N := by
      rw [←hsum]
      exact Finset.single_le_sum (fun j _ => Nat.zero_le (a j)) (Finset.mem_univ i)
    let r : Fin w → Fin (N+1) := fun i => ⟨a i,by have hi := hai i;omega⟩
    apply Finset.mem_image.mpr
    refine ⟨r,?_,?_⟩
    · apply (mem_stableGenusAllocations w N p r).mpr
      exact ⟨hsum,hstable⟩
    · funext i
      rfl

/-- Full source classification of the actual joined genus set: planar caps,
exact Euler sum, and every remaining vertex stable before extra cusps. -/
lemma joinedAllocations_exact (b w N : ℕ) (p : Fin w → ℕ) (a : Fin (b+w) → ℕ) :
    a ∈ joinedAllocations b w N p ↔
      (∀ i : Fin b, a (Fin.castAdd w i) = 0) ∧ (∑ i, a i) = N ∧
        ∀ i : Fin w, Stable (a (Fin.natAdd b i)) (p i) := by
  constructor
  · intro ha
    have hsum := joinedAllocations_genus_sum b w N p a ha
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp ha
    refine ⟨?_,hsum,?_⟩
    · intro i
      simp only [joinedGenus,Fin.append_left]
    · intro i
      simpa only [joinedGenus,Fin.append_right,natGenus] using
        ((mem_stableGenusAllocations w N p r).mp hr).2 i
  · rintro ⟨hzero,hsum,hstable⟩
    let tail : Fin w → ℕ := fun i => a (Fin.natAdd b i)
    have htailSum : (∑ i, tail i) = N := by
      rw [Fin.sum_univ_add] at hsum
      simpa only [hzero,Finset.sum_const_zero,zero_add] using hsum
    have htail : tail ∈ stableNatAllocations w N p :=
      (stableNatAllocations_exact w N p tail).mpr ⟨htailSum,hstable⟩
    obtain ⟨r,hr,he⟩ := Finset.mem_image.mp htail
    apply Finset.mem_image.mpr
    refine ⟨r,hr,?_⟩
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [joinedGenus,Fin.append_left,hzero]
    · have h := congrFun he j
      simpa only [joinedGenus,Fin.append_right,tail] using h

lemma zero_stable_allocations (N : ℕ) (hN : 0 < N) (p : Fin 0 → ℕ) :
    stableGenusAllocations 0 N p = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro a ha
  have hs := ((mem_stableGenusAllocations 0 N p a).mp ha).1
  simp only [Finset.univ_eq_empty,Finset.sum_empty] at hs
  omega

end WP.V5.Stage1.ClassifiedCoefficient
