import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Instances.Real.Lemmas

/-! Partition a finitely supported signed trace term by its genuine classes. -/

noncomputable section
set_option autoImplicit false
set_option warningAsError true

namespace WP.V5.Spectral.ActualTraceDeterministic

open Set

/-- A signed finitely supported sum is exactly the sum over the unique
finite keys of its nonzero entries. The class relation may have additional
zero-weight entries with the same key. -/
theorem tsum_eq_finite_classes {α κ : Type*} (f : α → ℝ)
    (hf : (Function.support f).Finite) (E : Set α)
    (s : Finset κ) (R : κ → Set α)
    (hR : ∀ k ∈ s, R k ⊆ E)
    (hKey : ∀ x ∈ E, f x ≠ 0 → ∃! k : {k // k ∈ s}, x ∈ R k.val) :
    (∑' x : E, f x) = ∑ k ∈ s, ∑' x : R k, f x := by
  classical
  have hS (k : κ) : Summable ((R k).indicator f) := by
    apply summable_of_hasFiniteSupport
    apply hf.subset
    intro x hx he
    exact hx (by simp [Set.indicator_apply,he])
  calc
    _ = ∑' x, E.indicator f x := tsum_subtype E f
    _ = ∑' x, ∑ k ∈ s, (R k).indicator f x := by
      apply tsum_congr
      intro x
      by_cases hx : f x = 0
      · simp only [Set.indicator_apply, hx, ite_self, Finset.sum_const_zero]
      · by_cases hE : x ∈ E
        · obtain ⟨k,hk,hOne⟩ := hKey x hE hx
          rw [indicator_of_mem hE]
          symm
          calc
            _ = (R k.val).indicator f x := Finset.sum_eq_single_of_mem k.val k.property
              (fun j hjs hNe => indicator_of_notMem (fun h => hNe
                (congrArg Subtype.val (hOne ⟨j,hjs⟩ h))) f)
            _ = f x := indicator_of_mem hk _
        · rw [indicator_of_notMem hE]
          symm
          exact Finset.sum_eq_zero fun j hjs =>
            indicator_of_notMem (fun h => hE (hR j hjs h)) f
    _ = ∑ k ∈ s, ∑' x, (R k).indicator f x :=
      Summable.tsum_finsetSum (fun k _ => hS k)
    _ = _ := Finset.sum_congr rfl fun k _ => (tsum_subtype (R k) f).symm

end WP.V5.Spectral.ActualTraceDeterministic
