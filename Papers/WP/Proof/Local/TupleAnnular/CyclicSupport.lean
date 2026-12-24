import Papers.WP.Proof.Local.TupleAnnular.CyclicStatistics

/-! The elementary j<=2 deduction on an actual based tuple. The subgroup is
the literal closure of B={a_i,a_i^-1}, not a freely supplied carrier label. -/

noncomputable section
set_option autoImplicit false
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups BigOperators Classical
namespace WP.V5.Local.TupleAnnular
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Factorial
open WP.V5.Local.TupleIntegral WP.V5.Local.Factorial.InversionProof

def basedLetters {j : ℕ} (a : Fin j → PSL2) : Finset PSL2 :=
  Finset.univ.image a ∪ Finset.univ.image (fun i => (a i)⁻¹)

def tupleGeneratedGroup {j : ℕ} (a : Fin j → PSL2) : Subgroup PSL2 :=
  Subgroup.closure (↑(basedLetters a) : Set PSL2)

theorem tuple_atom_mem {j : ℕ} (a : Fin j → PSL2) (i : Fin j) :
    a i ∈ tupleGeneratedGroup a := by
  apply Subgroup.subset_closure
  exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)

theorem tupleGeneratedGroup_le {j : ℕ} (a : Fin j → PSL2) (Gamma : Subgroup PSL2)
    (ha : ∀ i, a i ∈ Gamma) : tupleGeneratedGroup a ≤ Gamma := by
  apply (Subgroup.closure_le Gamma).2
  intro b hb
  rcases Finset.mem_union.mp hb with hb | hb
  · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hb
    exact ha i
  · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hb
    exact Gamma.inv_mem (ha i)

/-- Exact last clause of the elementary-support argument: distinct AMBIENT
primitive tuple entries in their actual cyclic generated subgroup are at most
the two opposite generators. The ambient group may be noncyclic. -/
theorem cyclic_generated_tuple_order_le_two {j : ℕ} (Gamma : Subgroup PSL2)
    (a : Fin j → PSL2) (ha : ∀ i, IsPrimitiveIn Gamma (a i))
    (hinj : Function.Injective a)
    (hcyclic : ∃ c : PSL2, tupleGeneratedGroup a = Subgroup.zpowers c) : j ≤ 2 := by
  obtain ⟨c, hc⟩ := hcyclic
  have hle := tupleGeneratedGroup_le a Gamma (fun i => (ha i).1)
  have hcGamma : c ∈ Gamma := hle (hc ▸ Subgroup.mem_zpowers c)
  have hpair (i : Fin j) : a i = c ∨ a i = c⁻¹ := by
    apply WP.V5.RootedHolonomy.primitive_eq_generator_or_inverse Gamma hcGamma (ha i)
    exact hc ▸ tuple_atom_mem a i
  let pair : Finset PSL2 := {c, c⁻¹}
  let toPair : Fin j → pair := fun i => ⟨a i, by
    simpa only [pair, Finset.mem_insert, Finset.mem_singleton] using hpair i⟩
  have hi : Function.Injective toPair := fun i k he => hinj (congrArg Subtype.val he)
  have hcard := Fintype.card_le_of_injective toPair hi
  have hp : pair.card ≤ 2 := Finset.card_le_two
  simp only [Fintype.card_fin, Fintype.card_coe] at hcard
  exact hcard.trans hp

end WP.V5.Local.TupleAnnular
