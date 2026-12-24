import Papers.WP.Proof.Geometry.Node.ActualProjectiveLineThreePointNormalization

/-! Any actual projective-line automorphism preserving a finite set of
actual special points is determined by the images of three chosen points. -/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory
open WP.Geometry.NonzeroProjectiveLine WP.Geometry.ProjectiveNodeComponents
open WP.Geometry.ProjectiveLineSpecialPoints

namespace WP.AlgebraicGeometry.MarkedCurves

variable (K : Type) [Field K]

private abbrev FieldPoint := Spec (CommRingCat.of K) ⟶ projectiveLine K

/-- The genuine projective-line automorphisms preserving the original
finite special set are finite once it contains three distinct sections. -/
theorem finite_actualProjectiveLine_specialPointStabilizer
    (P : Set (FieldPoint K)) (hP : P.Finite)
    (s : Fin 3 → FieldPoint K) (hs : ∀ i, s i ∈ P)
    (hOver : ∀ i, s i ≫ lineStructureMorphism K = 𝟙 _)
    (hDistinct : Function.Injective s) :
    Finite {e : projectiveLine K ≅ projectiveLine K //
      e.hom ≫ lineStructureMorphism K = lineStructureMorphism K ∧
      ∀ a ∈ P, a ≫ e.hom ∈ P} := by
  let : Finite P := hP.to_subtype
  let E := {e : projectiveLine K ≅ projectiveLine K //
    e.hom ≫ lineStructureMorphism K = lineStructureMorphism K ∧
    ∀ a ∈ P, a ≫ e.hom ∈ P}
  let read (e : E) (i : Fin 3) : P := ⟨s i ≫ e.1.hom, e.2.2 (s i) (hs i)⟩
  refine Finite.of_injective read fun e f hEq => ?_
  let t (i : Fin 3) := s i ≫ e.1.hom
  have htOver (i : Fin 3) : t i ≫ lineStructureMorphism K = 𝟙 _ := by
    change (s i ≫ e.1.hom) ≫ lineStructureMorphism K = 𝟙 _
    rw [Category.assoc, e.2.1, hOver]
  have htDistinct : Function.Injective t := fun _ _ h => hDistinct ((cancel_mono e.1.hom).mp h)
  have hRead (i : Fin 3) : s i ≫ e.1.hom = s i ≫ f.1.hom :=
    congrArg Subtype.val (congrFun hEq i)
  obtain ⟨a, ha, _⟩ := original_projectiveLine_three_point_normalization K t htOver htDistinct
  obtain ⟨b, _, hb⟩ := original_projectiveLine_three_point_normalization K s hOver hDistinct
  have eNorm : e.1 ≪≫ a = b := hb _ ⟨by simp [ha.1, e.2.1], fun i => by
    change s i ≫ e.1.hom ≫ a.hom = specialPoint K i
    exact (Category.assoc _ _ _).symm.trans (ha.2 i)⟩
  have fNorm : f.1 ≪≫ a = b := hb _ ⟨by simp [ha.1, f.2.1], fun i => by
    change s i ≫ f.1.hom ≫ a.hom = specialPoint K i
    rw [← Category.assoc, ← hRead i]
    exact ha.2 i⟩
  apply Subtype.ext
  apply Iso.ext
  apply (cancel_mono a.hom).mp
  exact congrArg Iso.hom (eNorm.trans fNorm.symm)

end WP.AlgebraicGeometry.MarkedCurves
