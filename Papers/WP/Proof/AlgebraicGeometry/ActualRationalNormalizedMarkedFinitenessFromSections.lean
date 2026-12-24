import Papers.WP.Proof.AlgebraicGeometry.ActualRationalNormalizationFiniteSpecialPointStabilizer
import Papers.WP.Proof.AlgebraicGeometry.StableMarkedFamilyCartesian

/-! The original normalized rational component has finite marked
automorphism group when its actual list contains three distinct sections. -/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory
open WP.Geometry.NonzeroProjectiveLine WP.Geometry.ProjectiveNodeComponents

namespace WP.AlgebraicGeometry.MarkedCurves

/-- Use the same actual marked list on the original normalized component
and on its identified projective line. -/
theorem finite_actualNormalizedRationalMarkedAutomorphisms {K : Type} [Field K]
    {X : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of K)) {n : ℕ}
    (s : Fin n → (Spec (CommRingCat.of K) ⟶ X)) (hs : ∀ j, s j ≫ q = 𝟙 _)
    (nThree : 3 ≤ n) (hDistinct : Function.Injective s)
    (E : X ≅ projectiveLine K) (hE : E.hom ≫ lineStructureMorphism K = q) :
    Finite (MarkedFamilyIso q q s s) := by
  let t (j : Fin n) := s j ≫ E.hom
  let M : MarkedFamilyIso q (lineStructureMorphism K) s t := ⟨E, hE, fun _ => rfl⟩
  have ht (j : Fin n) : t j ≫ lineStructureMorphism K = 𝟙 _ := by
    change (s j ≫ E.hom) ≫ lineStructureMorphism K = 𝟙 _
    rw [Category.assoc, hE, hs]
  have hInjective : Function.Injective t := fun _ _ h => hDistinct ((cancel_mono E.hom).mp h)
  let P := Set.range t
  let a (j : Fin 3) := t (Fin.castLEEmb nThree j)
  let : Finite {e : projectiveLine K ≅ projectiveLine K //
      e.hom ≫ lineStructureMorphism K = lineStructureMorphism K ∧
      ∀ p ∈ P, p ≫ e.hom ∈ P} :=
    finite_actualProjectiveLine_specialPointStabilizer K P (Set.finite_range t) a
      (fun j => ⟨Fin.castLEEmb nThree j, rfl⟩)
      (fun j => ht (Fin.castLEEmb nThree j))
      (hInjective.comp (Fin.castLEEmb nThree).injective)
  let read (e : MarkedFamilyIso (lineStructureMorphism K) (lineStructureMorphism K) t t) :
      {f : projectiveLine K ≅ projectiveLine K //
        f.hom ≫ lineStructureMorphism K = lineStructureMorphism K ∧
        ∀ p ∈ P, p ≫ f.hom ∈ P} :=
    ⟨e.iso, e.hom_over, by
      rintro _ ⟨j, rfl⟩
      exact ⟨j, (e.marks j).symm⟩⟩
  have hRead : Function.Injective read := fun _ _ h =>
    MarkedFamilyIso.ext_iso (congrArg Subtype.val h)
  exact Finite.of_injective (read ∘ M.automorphismEquiv) (hRead.comp M.automorphismEquiv.injective)

end WP.AlgebraicGeometry.MarkedCurves
