import Papers.WP.Proof.Local.TupleAnnular.CyclicSupport
import Mathlib.Algebra.Group.Pointwise.Finset.Basic

/-! Literal B union B^2 from the actual based tuple, with the exact source
cardinality/displacement budget. These are no substitute for its filled
geodesic carrier, whose construction and classification remain open. -/

noncomputable section
set_option autoImplicit false
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups BigOperators Classical Pointwise
namespace WP.V5.Local.TupleAnnular
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Factorial
open WP.V5.Local.TupleIntegral WP.V5.Local.Factorial.InversionProof

def shortBasedWords {j : ℕ} (a : Fin j → PSL2) : Finset PSL2 :=
  basedLetters a ∪ basedLetters a * basedLetters a

theorem basedLetters_card_le {j : ℕ} (a : Fin j → PSL2) :
    (basedLetters a).card ≤ 2 * j := by
  have h1 : (Finset.univ.image a).card ≤ j := by
    simpa only [Finset.card_univ, Fintype.card_fin] using Finset.card_image_le (s := Finset.univ) (f := a)
  have h2 : (Finset.univ.image (fun i => (a i)⁻¹)).card ≤ j := by
    simpa only [Finset.card_univ, Fintype.card_fin] using
      Finset.card_image_le (s := Finset.univ) (f := fun i => (a i)⁻¹)
  exact (Finset.card_union_le _ _).trans (by omega)

theorem shortBasedWords_card_le {j : ℕ} (a : Fin j → PSL2) :
    (shortBasedWords a).card ≤ 2 * j + (2 * j) ^ 2 := by
  have hb := basedLetters_card_le a
  have hm := Finset.card_mul_le (s := basedLetters a) (t := basedLetters a)
  have hu := Finset.card_union_le (basedLetters a) (basedLetters a * basedLetters a)
  change _ ≤ _ at hu
  change (shortBasedWords a).card ≤ _ at hu
  have hm' : (basedLetters a).card * (basedLetters a).card ≤ (2 * j) ^ 2 := by
    simpa only [pow_two] using Nat.mul_le_mul hb hb
  exact hu.trans (Nat.add_le_add hb (hm.trans hm'))

theorem displacement_inv_eq (a : PSL2) : displacement a⁻¹ = displacement a := by
  exact WP.V5.RootedHolonomy.displacement_inv a UpperHalfPlane.I

theorem displacement_mul_le (a b : PSL2) :
    displacement (a * b) ≤ displacement a + displacement b := by
  change dist UpperHalfPlane.I ((a * b) • UpperHalfPlane.I) ≤
    dist UpperHalfPlane.I (a • UpperHalfPlane.I) + dist UpperHalfPlane.I (b • UpperHalfPlane.I)
  rw [mul_smul]
  calc
    _ ≤ dist UpperHalfPlane.I (a • UpperHalfPlane.I) +
        dist (a • UpperHalfPlane.I) (a • (b • UpperHalfPlane.I)) := dist_triangle _ _ _
    _ = _ := by rw [(isometry_smul ℍ a).dist_eq]

theorem basedLetters_displacement_le {j : ℕ} (a : Fin j → PSL2) (R : ℝ)
    (ha : ∀ i, displacement (a i) ≤ R) (b : PSL2) (hb : b ∈ basedLetters a) :
    displacement b ≤ R := by
  rcases Finset.mem_union.mp hb with hb | hb
  · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hb
    exact ha i
  · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hb
    rw [displacement_inv_eq]
    exact ha i

theorem shortBasedWords_displacement_le {j : ℕ} (a : Fin j → PSL2) (R : ℝ)
    (hR : 0 ≤ R) (ha : ∀ i, displacement (a i) ≤ R)
    (b : PSL2) (hb : b ∈ shortBasedWords a) : displacement b ≤ 2 * R := by
  rcases Finset.mem_union.mp hb with hb | hb
  · exact (basedLetters_displacement_le a R ha b hb).trans (by linarith)
  · obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_mul.mp hb
    exact (displacement_mul_le u v).trans (by
      linarith [basedLetters_displacement_le a R ha u hu,
        basedLetters_displacement_le a R ha v hv])

/-- The exact Lambda_0 budget for the literal short-word displacement sum.
The later closed-geodesic/carrier statements still need their actual geometry. -/
theorem shortBasedWords_total_displacement_le {j : ℕ} (a : Fin j → PSL2) (R : ℝ)
    (hR : 0 ≤ R) (ha : ∀ i, displacement (a i) ≤ R) :
    (∑ b ∈ shortBasedWords a, displacement b) ≤
      2 * R * (2 * (j : ℝ) + (2 * (j : ℝ)) ^ 2) := by
  have hc : ((shortBasedWords a).card : ℝ) ≤ 2 * (j : ℝ) + (2 * (j : ℝ)) ^ 2 := by
    exact_mod_cast shortBasedWords_card_le a
  calc
    _ ≤ ∑ _b ∈ shortBasedWords a, (2 * R) :=
      Finset.sum_le_sum fun b hb => shortBasedWords_displacement_le a R hR ha b hb
    _ = 2 * R * ((shortBasedWords a).card : ℝ) := by simp [mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left hc (by positivity)

end WP.V5.Local.TupleAnnular
