import Papers.WP.Proof.AlgebraicGeometry.ActualValuedThreeChain
import Papers.WP.Proof.AlgebraicGeometry.ActualValuedInitialThree
import Papers.WP.Proof.AlgebraicGeometry.ActualValuedPrestableModel
import Papers.WP.Proof.AlgebraicGeometry.ActualValuedComponentAutomorphisms

/-! The normalized marked rational model is stable on all geometric fibres. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial TopologicalSpace
open WP.Geometry WP.AlgebraicGeometry.UniversalSmoothing
open scoped WP.Geometry.RelativeP1 WP.AlgebraicGeometry.UniversalSmoothing.BaseChange
  WP.AlgebraicGeometry.UniversalSmoothing.ActualOverlaps

namespace WP.AlgebraicGeometry.MarkedCurves.SepTree

open WP.Geometry.Prestable RelativeP1 WP.AlgebraicGeometry.CurveGenus

variable {R K I : Type} [CommRing R] [Algebra ℂ R] [Nontrivial R] [Field K]
local notation "B" => Spec (CommRingCat.of R)
local notation "k" => Spec (CommRingCat.of K)

namespace Model

variable {n : ℕ} {ρ : ℂ[X] →+* R} {x : I → R} (D : Model ρ x)
    (h : MarkedChain (toBase ℂ R ρ) D.down (points R ρ x) D.marks)
    (h01 : ∃ i j, x i = 0 ∧ x j = 1) (e : Option I ≃ Fin n)

include h h01 in
-- Use the same ordering of the marked sections in the original and the modified fibre.
theorem three_special (y : k ⟶ B) :
    ThreeSpecial (fibreMarks (D.prestable e.symm.toEmbedding) y) := by
  let q := toBase ℂ R ρ
  have hs (i : Option I) : (y ≫ points R ρ x i) ≫ q = 𝟙 _ ≫ y := by
    have h₀ : points R ρ x i ≫ q = 𝟙 _ := (points_chart R ρ x i).some.section_eq
    rw [Category.assoc, h₀, Category.comp_id, Category.id_comp]
  let a (i : Option I) := pullback.lift (y ≫ points R ρ x i) (𝟙 _) (hs i)
  have ha (i : Option I) : a i ≫ pullback.fst q y = y ≫ points R ρ x i :=
    pullback.lift_fst _ _ _
  have ha' (i : Option I) : a i ≫ pullback.snd q y = 𝟙 _ := pullback.lift_snd _ _ _
  let s := fibreMarks (D.prestable e.symm.toEmbedding) y
  let b (i : Option I) : k ⟶ pullback D.projection y := s (e i)
  have hb (i : Option I) : b i ≫ pullback.fst D.projection y = y ≫ D.marks i := by
    have he : b i ≫ pullback.fst D.projection y = y ≫ D.marks (e.symm (e i)) :=
      pullback.lift_fst _ _ _
    rwa [e.symm_apply_apply] at he
  have hb' (i : Option I) : b i ≫ pullback.snd D.projection y = 𝟙 _ := pullback.lift_snd _ _ _
  have ht := h.three y a ha ha' b hb hb' (initial_three ρ x h01 y a ha ha')
  intro Z hZ
  obtain ⟨c, hc, hc'⟩ := ht Z hZ
  refine ⟨c, hc, fun i => ⟨(hc' i).1, ?_⟩⟩
  rcases (hc' i).2 with ⟨j, hj⟩ | hW
  · exact Or.inl ⟨e j, hj⟩
  exact Or.inr hW

/-- The actual separated model, with finite automorphisms and the prescribed labels. -/
def stable (h : MarkedChain (toBase ℂ R ρ) D.down (points R ρ x) D.marks)
    (h01 : ∃ i j, x i = 0 ∧ x j = 1) (e : Option I ≃ Fin n) :
    StableMarkedCurveFamily (B) 0 n :=
  from_three (D.prestable e.symm.toEmbedding)
    (Spec.algebraMap ℂ R ≫ Spec.algebraMap ℚ ℂ) (fun _ _ _ y => D.three_special h h01 e y)

end Model

end WP.AlgebraicGeometry.MarkedCurves.SepTree
