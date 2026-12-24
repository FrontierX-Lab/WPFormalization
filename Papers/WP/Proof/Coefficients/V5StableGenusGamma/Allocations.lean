import Papers.WP.Proof.Coefficients.V5StableGenusGamma.Vectors
import Papers.WP.Proof.Statements.Basic

set_option autoImplicit false
noncomputable section
namespace WP.V5.Stage1.StableGenusGamma
open Finset
open scoped BigOperators

/-- All ordered exterior genus allocations with exact total genus N and
vertex types stable before adding any extra cusp labels. -/
def stableGenusAllocations (w N : ℕ) (p : Fin w → ℕ) : Finset (Fin w → Fin (N+1)) :=
  univ.filter (fun a => (∑ i, (a i : ℕ)) = N ∧ ∀ i, Stable (a i) (p i))

def totalComplexity (w N : ℕ) (p : Fin w → ℕ) : ℕ := 2*N + (∑ i, p i) - 2*w

def allocationDeficits (w N : ℕ) (p : Fin w → ℕ) (a : Fin w → Fin (N+1)) : Fin w → ℕ :=
  fun i => complexity (a i) (p i) - 1

@[simp] lemma mem_stableGenusAllocations (w N : ℕ) (p : Fin w → ℕ) (a : Fin w → Fin (N+1)) :
    a ∈ stableGenusAllocations w N p ↔ (∑ i, (a i : ℕ)) = N ∧ ∀ i, Stable (a i) (p i) := by
  simp only [stableGenusAllocations,mem_filter,mem_univ,true_and]

lemma allocation_complexity_sum (w N : ℕ) (p : Fin w → ℕ) (a : Fin w → Fin (N+1))
    (ha : a ∈ stableGenusAllocations w N p) :
    (∑ i, complexity (a i) (p i)) = totalComplexity w N p := by
  have has := (mem_stableGenusAllocations w N p a).mp ha
  have he (i : Fin w) : complexity (a i) (p i) + 2 = 2*(a i : ℕ) + p i := by
    have hs := has.2 i
    unfold Stable complexity at *
    omega
  have hsum : (∑ i, complexity (a i) (p i)) + 2*w = 2*N + ∑ i, p i := by
    calc
      _ = ∑ i, (complexity (a i) (p i) + 2) := by
        simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id]
        omega
      _ = ∑ i, (2*(a i : ℕ) + p i) := sum_congr rfl (fun i _ => he i)
      _ = _ := by rw [sum_add_distrib,←mul_sum,has.1]
  unfold totalComplexity
  omega

lemma allocation_deficit_sum (w N : ℕ) (p : Fin w → ℕ) (a : Fin w → Fin (N+1))
    (ha : a ∈ stableGenusAllocations w N p) :
    (∑ i, allocationDeficits w N p a i) = totalComplexity w N p - w := by
  have has := (mem_stableGenusAllocations w N p a).mp ha
  have he (i : Fin w) : allocationDeficits w N p a i + 1 = complexity (a i) (p i) := by
    have hs := has.2 i
    unfold allocationDeficits Stable complexity at *
    omega
  have hsum : (∑ i, allocationDeficits w N p a i) + w = totalComplexity w N p := by
    calc
      _ = ∑ i, (allocationDeficits w N p a i + 1) := by
        simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id,mul_one]
      _ = ∑ i, complexity (a i) (p i) := sum_congr rfl (fun i _ => he i)
      _ = _ := allocation_complexity_sum w N p a ha
  omega

lemma allocation_total_ge_card (w N : ℕ) (p : Fin w → ℕ) (a : Fin w → Fin (N+1))
    (ha : a ∈ stableGenusAllocations w N p) : w ≤ totalComplexity w N p := by
  have hs := (mem_stableGenusAllocations w N p a).mp ha
  calc
    w = ∑ _i : Fin w, 1 := by simp
    _ ≤ ∑ i, complexity (a i) (p i) := by
      apply sum_le_sum
      intro i _
      have hi := hs.2 i
      unfold Stable complexity at *
      omega
    _ = _ := allocation_complexity_sum w N p a ha

lemma allocation_encoding_injective (w N : ℕ) (p : Fin w → ℕ) :
    Set.InjOn (fun a => encodeVector w (allocationDeficits w N p a))
      (stableGenusAllocations w N p : Set (Fin w → Fin (N+1))) := by
  intro a ha b hb he
  have has := (mem_stableGenusAllocations w N p a).mp ha
  have hbs := (mem_stableGenusAllocations w N p b).mp hb
  funext i
  apply Fin.ext
  have hi := congrArg (fun q : ℕ →₀ ℕ => q i.val) he
  simp only [encodeVector_apply,allocationDeficits] at hi
  have hai := has.2 i
  have hbi := hbs.2 i
  unfold Stable complexity at *
  omega

end WP.V5.Stage1.StableGenusGamma
