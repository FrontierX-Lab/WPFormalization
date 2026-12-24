import Papers.WP.Proof.Geometry.ActualGlobalConicFamily

/-! The genuine relative gluing identifies compatible maps from the three
original marked conics, keeping their actual overlap maps. -/

noncomputable section

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.GlobalFourMarked

namespace WP.Geometry.GlobalConormal

variable (K : Type) [Field K]

private def actualLogarithmicMapCocone {Y : Scheme}
    (f : Fin 3 → (ProjectiveMarkedSmoothing.Family K ⟶ Y))
    (hf : ∀ i, conicEmbedding K i ≫ f i = conicEmbedding K 0 ≫ f 0) :
    Cocone (conicDiagram K) where
  pt := Y
  ι :=
    { app := fun j =>
        match j with
        | none => conicEmbedding K 0 ≫ f 0
        | some i => f i
      naturality := by
        intro i j g
        cases g with
        | id i =>
          change (conicDiagram K).map (𝟙 i) ≫ _ = _ ≫ ((Functor.const Index).obj Y).map (𝟙 i)
          rw [(conicDiagram K).map_id i, ((Functor.const Index).obj Y).map_id i,
            Category.id_comp, Category.comp_id]
        | init j =>
          change conicEmbedding K j ≫ f j = (conicEmbedding K 0 ≫ f 0) ≫ 𝟙 Y
          rw [Category.comp_id, hf j] }

/-- The actual morphism on the original glued total scheme. Its sole
compatibility condition concerns the actual common relative line. -/
def actualLogarithmicMapDescend {Y : Scheme}
    (f : Fin 3 → (ProjectiveMarkedSmoothing.Family K ⟶ Y))
    (hf : ∀ i, conicEmbedding K i ≫ f i = conicEmbedding K 0 ≫ f 0) : Total K ⟶ Y :=
  colimit.desc (conicDiagram K) (actualLogarithmicMapCocone K f hf)

@[reassoc] theorem localInclusion_actualLogarithmicMapDescend {Y : Scheme}
    (f : Fin 3 → (ProjectiveMarkedSmoothing.Family K ⟶ Y))
    (hf : ∀ i, conicEmbedding K i ≫ f i = conicEmbedding K 0 ≫ f 0) (i : Fin 3) :
    localInclusion K i ≫ actualLogarithmicMapDescend K f hf = f i :=
  colimit.ι_desc (actualLogarithmicMapCocone K f hf) (some i)

end WP.Geometry.GlobalConormal
