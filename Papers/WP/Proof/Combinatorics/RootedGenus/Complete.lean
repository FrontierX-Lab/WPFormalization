import Papers.WP.Proof.Combinatorics.RootedGenus.Data

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
noncomputable section
open scoped BigOperators Classical
namespace WP.V5.Stage1.RootedGenus
open WP.External WP.Critical WP.V5.Stage1.CarrierCut WP.V5.Stage1.GraphCoefficient
variable {q : ℕ}

lemma assemble_injective (U : Finset (Fin q)) (h : Fin q → ℕ) : Function.Injective (assemble U h) := by
  intro b c he
  funext j
  have hj := congrFun he (outsideEnum U j).val
  simpa only [assemble_outside] using hj

lemma assemble_recover (U : Finset (Fin q)) (h a : Fin q → ℕ) (hr : ∀ i∈U, a i=h i) :
    assemble U h (fun j => a (outsideEnum U j).val)=a := by
  funext i
  by_cases hi : i∈U
  · rw [assemble_root U h _ i hi]
    exact (hr i hi).symm
  · rw [assemble,dite_eq_right hi]
    apply congrArg a
    exact congrArg Subtype.val ((outsideEnum U).apply_symm_apply _)

/-- Every actual Euler allocation forces d<=g; this is not a new range
hypothesis and rules out the artificial g-d=0 allocations when g<d. -/
lemma deficit_le_of_euler {r g : ℕ} (S : CutSkeleton r q) (hS : S.Connected)
    (U : Finset (Fin q)) (h a : Fin q → ℕ) (hr : ∀ i∈U, a i=h i)
    (hEuler : (∑ i, a i)+r+1=g+q) : genusDeficit r q U h ≤ g := by
  have hroots : (∑ i∈U, a i)=∑ i∈U, h i := Finset.sum_congr rfl hr
  have hle : (∑ i∈U, h i) ≤ ∑ i, a i := by
    rw [←hroots]
    exact Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
  have hb := genusDeficit_balance S hS U h
  omega

/-- The complete ORIGINAL genus family, with its impossible g<d branch
explicitly empty. It does not mistake truncated subtraction for a real Euler
allocation. All unbounded-natural valid allocations are included. -/
def completeGenusFamily (r : ℕ) (U : Finset (Fin q)) (h : Fin q → ℕ) (g : ℕ) : Finset (Fin q → ℕ) :=
  if genusDeficit r q U h ≤ g then
    (genusAllocations (Finset.univ\U).card g (genusDeficit r q U h)).image
      (fun b => assemble U h (fun j => (b j).val))
  else ∅

/-- Full iff with the actual root equalities and original Euler, for ALL g,
including empty exterior/root sets and the impossible deficit prefix. -/
theorem completeGenusFamily_exact {r : ℕ} (S : CutSkeleton r q) (hS : S.Connected)
    (U : Finset (Fin q)) (h : Fin q → ℕ) (g : ℕ) (a : Fin q → ℕ) :
    a ∈ completeGenusFamily r U h g ↔ (∀ i∈U, a i=h i) ∧ (∑ i, a i)+r+1=g+q := by
  by_cases hd : genusDeficit r q U h ≤ g
  · rw [completeGenusFamily,ite_eq_left hd]
    constructor
    · intro ha
      obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ha
      exact ⟨fun i hi => assemble_root U h _ i hi,assemble_euler S hS U h hd b hb⟩
    · rintro ⟨hr,hEuler⟩
      have hconn : (S.cutData a (fun i : Fin 0 => Fin.elim0 i)).ConnectedWithin Finset.univ := hS
      have htotal : (∑ i, a i) ≤ g := total_genus_le (S.cutData a (fun i : Fin 0 => Fin.elim0 i)) hconn g hEuler
      have hbound (i : Fin q) : a i ≤ g :=
        (Finset.single_le_sum (f:=a) (fun j _ => Nat.zero_le (a j)) (Finset.mem_univ i)).trans htotal
      let b : Fin (Finset.univ\U).card → Fin (g+1) :=
        fun j => ⟨a (outsideEnum U j).val,Nat.lt_succ_of_le (hbound _)⟩
      have hparts : (∑ i∈Finset.univ\U, a i)+(∑ i∈U, a i)=∑ i, a i :=
        Finset.sum_sdiff (Finset.subset_univ U)
      have hroots : (∑ i∈U, a i)=∑ i∈U, h i := Finset.sum_congr rfl hr
      have hbal := genusDeficit_balance S hS U h
      have hb : b ∈ genusAllocations (Finset.univ\U).card g (genusDeficit r q U h) := by
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _,?_⟩
        change (∑ j, a (outsideEnum U j).val)=g-genusDeficit r q U h
        rw [sum_outside]
        omega
      exact Finset.mem_image.mpr ⟨b,hb,assemble_recover U h a hr⟩
  · rw [completeGenusFamily,ite_eq_right hd]
    constructor
    · intro ha
      exact False.elim (Finset.notMem_empty _ ha)
    · rintro ⟨hr,hEuler⟩
      exact False.elim (hd (deficit_le_of_euler S hS U h a hr hEuler))

end WP.V5.Stage1.RootedGenus
