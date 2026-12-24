import Papers.WP.Proof.AlgebraicGeometry.ActualAdicCompletionOfQuotientIsos
import Mathlib.RingTheory.Ideal.Prod

/-! Completion at an original branch of a product ring retains that branch. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry

variable {R S : Type} [CommRing R] [CommRing S]

private theorem fst_pow (I : Ideal R) (n : ℕ) :
    (I.comap (RingHom.fst R S)) ^ n = (I ^ n).comap (RingHom.fst R S) := by
  have shape (J : Ideal R) : J.comap (RingHom.fst R S) = J.prod (⊤ : Ideal S) := by
    ext x
    rw [Ideal.mem_comap, Ideal.mem_prod]
    change x.1 ∈ J ↔ x.1 ∈ J ∧ x.2 ∈ (⊤ : Ideal S)
    simp
  rw [shape, shape, Ideal.ideal_prod_eq ((I.prod (⊤ : Ideal S)) ^ n)]
  simp only [Ideal.map_pow, Ideal.map_fst_prod, Ideal.map_snd_prod, Ideal.top_pow]

private theorem snd_pow (J : Ideal S) (n : ℕ) :
    (J.comap (RingHom.snd R S)) ^ n = (J ^ n).comap (RingHom.snd R S) := by
  have shape (I : Ideal S) : I.comap (RingHom.snd R S) = (⊤ : Ideal R).prod I := by
    ext x
    rw [Ideal.mem_comap, Ideal.mem_prod]
    change x.2 ∈ I ↔ x.1 ∈ (⊤ : Ideal R) ∧ x.2 ∈ I
    simp
  rw [shape, shape, Ideal.ideal_prod_eq (((⊤ : Ideal R).prod J) ^ n)]
  simp only [Ideal.map_pow, Ideal.map_fst_prod, Ideal.map_snd_prod, Ideal.top_pow]

/-- The actual first projection identifies the completion at the first branch of the product. -/
theorem actualAdicCompletionProduct_fst_bijective (I : Ideal R) :
    Function.Bijective (adicCompletionMap_of_map_le (RingHom.fst R S)
      (I.comap (RingHom.fst R S)) I Ideal.map_comap_le) :=
  actualAdicCompletionMap_bijective_of_quotients _ _ _ _ Prod.fst_surjective
    (fun n => (fst_pow (S := S) I n).ge)

/-- The actual second projection identifies the completion at the second branch of the product. -/
theorem actualAdicCompletionProduct_snd_bijective (J : Ideal S) :
    Function.Bijective (adicCompletionMap_of_map_le (RingHom.snd R S)
      (J.comap (RingHom.snd R S)) J Ideal.map_comap_le) :=
  actualAdicCompletionMap_bijective_of_quotients _ _ _ _ Prod.snd_surjective
    (fun n => (snd_pow (R := R) J n).ge)

end WP.AlgebraicGeometry
