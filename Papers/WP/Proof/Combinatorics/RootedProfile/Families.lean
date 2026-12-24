import Papers.WP.Proof.Combinatorics.RootedTransfer.Orbit

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
noncomputable section
open scoped BigOperators Classical
namespace WP.V5.Stage1.RootedProfile
open WP.External WP.Critical WP.V5.Stage1.RootedGenus
variable {q : ℕ}

/-- Literal original outside genus vector, with the complete fixed vertex
enumeration; no classification, exponent or growth result is included. -/
def outsideGenus (U : Finset (Fin q)) (a : Fin q → ℕ) : Fin (Finset.univ\U).card → ℕ :=
  fun j => a (outsideEnum U j).val

lemma outsideGenus_assemble (U : Finset (Fin q)) (h : Fin q → ℕ)
    (a : Fin (Finset.univ\U).card → ℕ) : outsideGenus U (assemble U h a)=a := by
  funext j
  exact assemble_outside U h a j

lemma assemble_euler_natural {r g : ℕ} (S : CutSkeleton r q) (hS : S.Connected)
    (U : Finset (Fin q)) (h : Fin q → ℕ) (hd : genusDeficit r q U h≤g)
    (a : Fin (Finset.univ\U).card → ℕ) (ha : (∑ j, a j)=g-genusDeficit r q U h) :
    (∑ i, assemble U h a i)+r+1=g+q := by
  rw [sum_assemble,ha]
  have hb := genusDeficit_balance S hS U h
  omega

/-- Complete original genus family constrained by a genuine finite exterior
allocation set, with impossible Euler deficit still empty. -/
def profileGenusFamily (r : ℕ) (U : Finset (Fin q)) (h : Fin q → ℕ) (g : ℕ)
    (A : Finset (Fin (Finset.univ\U).card → ℕ)) : Finset (Fin q → ℕ) :=
  if genusDeficit r q U h≤g then A.image (assemble U h) else ∅

/-- Exact ORIGINAL root, Euler and outside-profile characterization. The
membership in A is ordinary finite genus data; there is no bound premise. -/
theorem profileGenusFamily_exact {r : ℕ} (S : CutSkeleton r q) (hS : S.Connected)
    (U : Finset (Fin q)) (h : Fin q → ℕ) (g : ℕ)
    (A : Finset (Fin (Finset.univ\U).card → ℕ))
    (hA : ∀ a∈A, (∑ j, a j)=g-genusDeficit r q U h) (a : Fin q → ℕ) :
    a∈profileGenusFamily r U h g A ↔
      (∀ i∈U, a i=h i) ∧ (∑ i, a i)+r+1=g+q ∧ outsideGenus U a∈A := by
  by_cases hd : genusDeficit r q U h≤g
  · rw [profileGenusFamily,ite_eq_left hd]
    constructor
    · intro ha
      obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ha
      exact ⟨fun i hi => assemble_root U h b i hi,assemble_euler_natural S hS U h hd b (hA b hb),by simpa only [outsideGenus_assemble] using hb⟩
    · rintro ⟨hr,_he,hb⟩
      exact Finset.mem_image.mpr ⟨outsideGenus U a,hb,assemble_recover U h a hr⟩
  · rw [profileGenusFamily,ite_eq_right hd]
    constructor
    · intro ha
      exact False.elim (Finset.notMem_empty _ ha)
    · rintro ⟨hr,he,_hb⟩
      exact False.elim (hd (deficit_le_of_euler S hS U h a hr he))

end WP.V5.Stage1.RootedProfile
