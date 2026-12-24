import Mathlib.AlgebraicGeometry.Gluing

/-! Compatible isomorphisms of the actual charts and of their overlaps identify
the two schemes, with explicit comparison on every chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves

universe u v

variable {X Y : Scheme.{u}} {J : Type v}
  {A B : J → Scheme.{u}} (a : ∀ i, A i ⟶ X) (b : ∀ i, B i ⟶ Y)
  [∀ i, IsOpenImmersion (a i)] [∀ i, IsOpenImmersion (b i)]

/-- Aligned open covers with the same actual overlaps determine an isomorphism. -/
theorem exists_actualOpenCoverIso_of_pairwise
    (ha : ∀ x : X, ∃ i, x ∈ Set.range (a i))
    (hb : ∀ y : Y, ∃ i, y ∈ Set.range (b i))
    (e : ∀ i, A i ≅ B i)
    (k : ∀ i j, pullback (a i) (a j) ≅ pullback (b i) (b j))
    (h₁ : ∀ i j, (k i j).hom ≫ pullback.fst (b i) (b j) =
      pullback.fst (a i) (a j) ≫ (e i).hom)
    (h₂ : ∀ i j, (k i j).hom ≫ pullback.snd (b i) (b j) =
      pullback.snd (a i) (a j) ≫ (e j).hom) :
    ∃ E : X ≅ Y, ∀ i, a i ≫ E.hom = (e i).hom ≫ b i := by
  let U : X.OpenCover :=
    { I₀ := J, X := A, f := a
      mem₀ := by rw [Scheme.presieve₀_mem_precoverage_iff]; exact ⟨ha, inferInstance⟩ }
  let V : Y.OpenCover :=
    { I₀ := J, X := B, f := b
      mem₀ := by rw [Scheme.presieve₀_mem_precoverage_iff]; exact ⟨hb, inferInstance⟩ }
  have fwd (i j : J) : pullback.fst (a i) (a j) ≫ (e i).hom ≫ b i =
      pullback.snd (a i) (a j) ≫ (e j).hom ≫ b j := by
    rw [← Category.assoc, ← h₁, Category.assoc, pullback.condition,
      ← Category.assoc, h₂, Category.assoc]
  have h₁' (i j : J) : (k i j).inv ≫ pullback.fst (a i) (a j) =
      pullback.fst (b i) (b j) ≫ (e i).inv := by
    apply (cancel_mono (e i).hom).mp
    rw [Category.assoc, ← h₁, Iso.inv_hom_id_assoc, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]
  have h₂' (i j : J) : (k i j).inv ≫ pullback.snd (a i) (a j) =
      pullback.snd (b i) (b j) ≫ (e j).inv := by
    apply (cancel_mono (e j).hom).mp
    rw [Category.assoc, ← h₂, Iso.inv_hom_id_assoc, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]
  have rev (i j : J) : pullback.fst (b i) (b j) ≫ (e i).inv ≫ a i =
      pullback.snd (b i) (b j) ≫ (e j).inv ≫ a j := by
    rw [← Category.assoc, ← h₁', Category.assoc, pullback.condition,
      ← Category.assoc, h₂', Category.assoc]
  let f := U.glueMorphisms (fun i ↦ (e i).hom ≫ b i) fwd
  let g := V.glueMorphisms (fun i ↦ (e i).inv ≫ a i) rev
  have hf (i : J) : a i ≫ f = (e i).hom ≫ b i := U.ι_glueMorphisms _ _ i
  have hg (i : J) : b i ≫ g = (e i).inv ≫ a i := V.ι_glueMorphisms _ _ i
  refine ⟨⟨f, g, ?_, ?_⟩, hf⟩
  · apply U.hom_ext
    intro i
    change a i ≫ f ≫ g = a i ≫ 𝟙 X
    rw [← Category.assoc, hf, Category.assoc, hg, Iso.hom_inv_id_assoc, Category.comp_id]
  · apply V.hom_ext
    intro i
    change b i ≫ g ≫ f = b i ≫ 𝟙 Y
    rw [← Category.assoc, hg, Category.assoc, hf, Iso.inv_hom_id_assoc, Category.comp_id]

end WP.AlgebraicGeometry.MarkedCurves
