import Papers.WP.Proof.Intersection.NormalizedFlows
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Finset.NoncommProd
import Mathlib.RingTheory.MvPowerSeries.Derivative

noncomputable section
open scoped BigOperators
namespace WP.Analysis.DifferentialPolynomials

private instance flows_left_commutative : LeftCommutative (fun k p => kdvEvolution k p) :=
  ⟨fun k l => kdvEvolution_commute k l⟩

/-- Unordered iteration is well-defined because all actual KdV flows commute. -/
def iteratedFlows (d : ℕ →₀ ℕ) (p : Jet) : Jet :=
  d.toMultiset.foldr (fun k q => kdvEvolution k q) p

@[simp] theorem iteratedFlows_zero (p : Jet) : iteratedFlows 0 p = p := rfl

theorem iteratedFlows_add_single (d : ℕ →₀ ℕ) (k : ℕ) (p : Jet) :
    iteratedFlows (d+Finsupp.single k 1) p = kdvEvolution k (iteratedFlows d p) := by
  rw [add_comm, iteratedFlows, Finsupp.toMultiset_add, Finsupp.toMultiset_single]
  simp only [one_nsmul, Multiset.singleton_add, Multiset.foldr_cons]
  rfl

theorem iteratedFlows_commute (d : ℕ →₀ ℕ) (k : ℕ) (p : Jet) :
    iteratedFlows d (kdvEvolution k p) = kdvEvolution k (iteratedFlows d p) := by
  unfold iteratedFlows
  generalize d.toMultiset = L
  induction L using Multiset.induction_on with
  | empty => rfl
  | cons l L ih =>
    simp only [Multiset.foldr_cons, ih]
    exact (kdvEvolution_commute l k) _

theorem iteratedFlows_add (d : ℕ →₀ ℕ) (p q : Jet) :
    iteratedFlows d (p+q) = iteratedFlows d p + iteratedFlows d q := by
  unfold iteratedFlows
  generalize d.toMultiset = L
  induction L using Multiset.induction_on with
  | empty => rfl
  | cons k L ih => simp only [Multiset.foldr_cons, ih, map_add]

theorem iteratedFlows_smul (d : ℕ →₀ ℕ) (a : ℚ) (p : Jet) :
    iteratedFlows d (a • p) = a • iteratedFlows d p := by
  unfold iteratedFlows
  generalize d.toMultiset = L
  induction L using Multiset.induction_on with
  | empty => rfl
  | cons k L ih => simp only [Multiset.foldr_cons, ih, Derivation.map_smul]

/-- Multi-index factorial used by the actual formal Taylor expansion. -/
def multiFactorial (d : ℕ →₀ ℕ) : ℕ := d.prod (fun _ n => n.factorial)

@[simp] theorem multiFactorial_zero : multiFactorial 0 = 1 := by simp [multiFactorial]

theorem multiFactorial_ne_zero (d : ℕ →₀ ℕ) : multiFactorial d ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro i hi
  exact Nat.factorial_ne_zero _

theorem multiFactorial_add_single (d : ℕ →₀ ℕ) (k : ℕ) :
    multiFactorial (d+Finsupp.single k 1) = (d k+1)*multiFactorial d := by
  have hf (e : ℕ →₀ ℕ) : multiFactorial e = (e k).factorial * multiFactorial (e.erase k) :=
    (Finsupp.mul_prod_erase' e k (fun (_ : ℕ) (n : ℕ) => Nat.factorial n)
      (fun _ => rfl)).symm
  rw [hf (d+Finsupp.single k 1), hf d]
  simp only [Finsupp.add_apply, Finsupp.single_eq_same, Nat.factorial_succ,
    Finsupp.erase_add, Finsupp.erase_single, add_zero]
  ring

end WP.Analysis.DifferentialPolynomials
