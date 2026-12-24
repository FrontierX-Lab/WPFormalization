import Papers.WP.Proof.Combinatorics.RootedSkeleton.SourcePrefactor
import Papers.WP.Proof.Coefficients.V5BoundaryGraphCoefficient.Definitions

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
noncomputable section
open scoped BigOperators Classical
namespace WP.V5.Stage1.RootedGenus
open WP.External WP.Critical WP.V5.Stage1.CarrierCut WP.V5.Stage1.GraphCoefficient
variable {q : ℕ}

def outsideEnum (U : Finset (Fin q)) : Fin (Finset.univ\U).card ≃ {i // i∈Finset.univ\U} :=
  (Fintype.equivFinOfCardEq (Fintype.card_coe (Finset.univ\U))).symm

def outsideIndex (U : Finset (Fin q)) (i : Fin q) (hi : i∉U) : Fin (Finset.univ\U).card :=
  (outsideEnum U).symm ⟨i,Finset.mem_sdiff.mpr ⟨Finset.mem_univ i,hi⟩⟩

def assemble (U : Finset (Fin q)) (h : Fin q → ℕ) (b : Fin (Finset.univ\U).card → ℕ) (i : Fin q) : ℕ :=
  if hi : i∈U then h i else b (outsideIndex U i hi)

lemma assemble_root (U : Finset (Fin q)) (h : Fin q → ℕ) (b : Fin (Finset.univ\U).card → ℕ)
    (i : Fin q) (hi : i∈U) : assemble U h b i=h i := by
  rw [assemble,dite_eq_left hi]

lemma assemble_outside (U : Finset (Fin q)) (h : Fin q → ℕ) (b : Fin (Finset.univ\U).card → ℕ)
    (j : Fin (Finset.univ\U).card) : assemble U h b (outsideEnum U j).val=b j := by
  have hi : (outsideEnum U j).val∉U := (Finset.mem_sdiff.mp (outsideEnum U j).property).2
  rw [assemble,dite_eq_right hi]
  apply congrArg b
  apply (outsideEnum U).injective
  exact ((outsideEnum U).apply_symm_apply _).trans (Subtype.ext rfl)

lemma sum_outside {M : Type*} [AddCommMonoid M] (U : Finset (Fin q)) (f : Fin q → M) :
    (∑ j : Fin (Finset.univ\U).card, f (outsideEnum U j).val)=∑ i∈Finset.univ\U, f i := by
  calc
    _ = ∑ i : {i // i∈Finset.univ\U}, f i.val := Equiv.sum_comp (outsideEnum U) (fun i => f i.val)
    _ = _ := by simp only [Finset.sum_coe_sort]

lemma prod_outside {M : Type*} [CommMonoid M] (U : Finset (Fin q)) (f : Fin q → M) :
    (∏ j : Fin (Finset.univ\U).card, f (outsideEnum U j).val)=∏ i∈Finset.univ\U, f i := by
  calc
    _ = ∏ i : {i // i∈Finset.univ\U}, f i.val := Equiv.prod_comp (outsideEnum U) (fun i => f i.val)
    _ = _ := by simp only [Finset.prod_coe_sort]

lemma sum_assemble (U : Finset (Fin q)) (h : Fin q → ℕ) (b : Fin (Finset.univ\U).card → ℕ) :
    (∑ i, assemble U h b i)=(∑ i∈U, h i)+(∑ j, b j) := by
  have hRoot : (∑ i∈U, assemble U h b i)=∑ i∈U, h i :=
    Finset.sum_congr rfl (fun i hi => assemble_root U h b i hi)
  have hOut : (∑ i∈Finset.univ\U, assemble U h b i)=∑ j, b j := by
    rw [←sum_outside U (assemble U h b)]
    apply Finset.sum_congr rfl
    intro j _
    exact assemble_outside U h b j
  have hp : (∑ i∈Finset.univ\U, assemble U h b i)+(∑ i∈U, assemble U h b i)=∑ i, assemble U h b i :=
    Finset.sum_sdiff (Finset.subset_univ U)
  rw [hRoot,hOut] at hp
  omega

def genusDeficit (r q : ℕ) (U : Finset (Fin q)) (h : Fin q → ℕ) : ℕ :=
  (∑ i∈U, h i)+r+1-q

lemma genusDeficit_balance {r : ℕ} (S : CutSkeleton r q) (hS : S.Connected)
    (U : Finset (Fin q)) (h : Fin q → ℕ) :
    genusDeficit r q U h+q=(∑ i∈U, h i)+r+1 := by
  have hc : q ≤ r+1 := connected_components_le S.emptyCuspData hS
  unfold genusDeficit
  omega

lemma assemble_euler {r g : ℕ} (S : CutSkeleton r q) (hS : S.Connected)
    (U : Finset (Fin q)) (h : Fin q → ℕ) (hd : genusDeficit r q U h ≤ g)
    (b : Fin (Finset.univ\U).card → Fin (g+1))
    (hb : b ∈ genusAllocations (Finset.univ\U).card g (genusDeficit r q U h)) :
    (∑ i, assemble U h (fun j => (b j).val) i)+r+1=g+q := by
  have hsum : (∑ j, (b j).val)=g-genusDeficit r q U h := (Finset.mem_filter.mp hb).2
  rw [sum_assemble]
  have hbal := genusDeficit_balance S hS U h
  omega

end WP.V5.Stage1.RootedGenus
