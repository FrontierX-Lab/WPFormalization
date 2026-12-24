import Papers.WP.Proof.AlgebraicGeometry.ActualValuedRationalBubblePull

/-! Transport of a rational tail through a neighbourhood of its centre. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial TopologicalSpace
open WP.Geometry WP.AlgebraicGeometry.UniversalSmoothing
open scoped WP.Geometry.RelativeP1 WP.AlgebraicGeometry.UniversalSmoothing.BaseChange
  WP.AlgebraicGeometry.UniversalSmoothing.ActualOverlaps

namespace WP.AlgebraicGeometry.MarkedCurves.SepTree

variable {R : Type} [CommRing R] {S T U V W Y Z : Scheme.{0}}
local notation "B" => Spec (CommRingCat.of R)
local notation "A" => Spec (CommRingCat.of (Polynomial R))
open NonzeroProjectiveLine ProjectiveNodeComponents ProjectiveLineSpecialPoints
open ProjectiveComponentSpecialPoints NodeIntersection ComponentStability
open WP.AlgebraicGeometry.NodalH1
open scoped WP.Geometry.ProjectiveNodeComponents WP.Geometry.NonzeroProjectiveLine

open scoped WP.Geometry.GeneralFieldFibre

variable {K : Type} [Field K] {X' Y' Z' : Scheme.{0}}
local notation "P" => projectiveLine K
local notation "k" => Spec (CommRingCat.of K)
local notation "π" => lineStructureMorphism K
local notation "o₀" => projectiveOrigin K

namespace Bubble

variable {a : U ⟶ S} {w : V ⟶ S} {g : W ⟶ U}
  [IsOpenImmersion a] [IsOpenImmersion w] (D : Patch a w g)
  (hc : ∀ x, x ∈ Set.range a ∨ x ∈ Set.range w)

include hc in
theorem patch_main (l : U ⟶ W) (hl : l ≫ g = 𝟙 _) :
    ∃ i : S ⟶ D.src, a ≫ i = l ≫ D.inside ∧ w ≫ i = D.outside ∧ i ≫ D.down = 𝟙 _ := by
  have hi : (l ≫ D.inside) ≫ D.down = a := by
    rw [Category.assoc, ← D.inner.w, ← Category.assoc, hl, Category.id_comp]
  have mix {T : Scheme.{0}} (u : T ⟶ U) (v : T ⟶ V) (h : u ≫ a = v ≫ w) :
      u ≫ l ≫ D.inside = v ≫ D.outside := by
    obtain ⟨z,hz,he⟩ := D.outer.exists_lift v (u ≫ l ≫ D.inside)
      (by rw [Category.assoc, hi, h])
    rw [Category.comp_id] at hz
    exact he.symm.trans (congrArg (· ≫ _) hz)
  let C := pairCover a w hc
  let L : ∀ b : Bool, C.X b ⟶ D.src
    | false => l ≫ D.inside
    | true => D.outside
  have H (b c : Bool) : pullback.fst (C.f b) (C.f c) ≫ L b =
      pullback.snd (C.f b) (C.f c) ≫ L c := by
    cases b <;> cases c
    · exact congrArg (· ≫ l ≫ D.inside) ((cancel_mono a).mp pullback.condition)
    · exact mix _ _ pullback.condition
    · exact (mix _ _ pullback.condition.symm).symm
    exact congrArg (· ≫ D.outside) ((cancel_mono w).mp pullback.condition)
  let i := C.glueMorphisms L H
  have h₁ : a ≫ i = l ≫ D.inside := C.ι_glueMorphisms L H false
  have h₂ : w ≫ i = D.outside := C.ι_glueMorphisms L H true
  refine ⟨i,h₁,h₂,?_⟩
  apply C.hom_ext
  intro b
  change Bool at b
  cases b
  · change a ≫ i ≫ D.down = a ≫ 𝟙 _
    rw [← Category.assoc,h₁,hi,Category.comp_id]
  change w ≫ i ≫ D.down = w ≫ 𝟙 _
  rw [← Category.assoc,h₂,← D.outer.w,Category.id_comp,Category.comp_id]

include hc in
/-- A rational bubble on the modified open gives a rational bubble on the global curve. -/
theorem patch {u : k ⟶ U} {s : k ⟶ S} [IsClosedImmersion s] [IsSeparated D.down]
    (hu : u ≫ a = s) (C : Bubble u g) :
    ∃ E : Bubble s D.down, E.tail = C.tail ≫ D.inside := by
  obtain ⟨i,h₁,h₂,hi⟩ := patch_main D hc C.main C.section_eq
  have : IsClosedImmersion (i ≫ D.down) := by rw [hi]; infer_instance
  have hI : IsPullback a C.main i D.inside := by
    apply IsPullback.of_bot _ h₁ D.inner.flip
    rw [C.section_eq,hi]
    exact IsPullback.of_vert_isIso (CommSq.mk (by simp))
  have he : (C.tail ≫ D.inside) ≫ D.down = π ≫ s := by
    rw [Category.assoc, ← D.inner.w, ← Category.assoc, C.tail_eq, Category.assoc, hu]
  have : IsProper (C.tail ≫ D.inside ≫ D.down) := by
    rw [← Category.assoc, he]
    let := ProjectiveLineRigidity.lineStructure_proper K
    infer_instance
  have : IsProper ((C.tail ≫ D.inside) ≫ D.down) := by rw [Category.assoc]; infer_instance
  refine ⟨⟨i, _, IsClosedImmersion.of_comp i D.down, ?_, hi, he, ?_, ?_⟩, rfl⟩
  · exact (IsClosedImmersion.iff_isProper_and_mono _).mpr
      ⟨IsProper.of_comp _ D.down,inferInstance⟩
  · rw [← hu]
    exact C.meet.paste_horiz hI
  apply Set.eq_univ_of_forall
  intro x
  rcases D.covers hc x with ⟨z,rfl⟩ | ⟨z,rfl⟩
  · rcases C.cover.symm.le (Set.mem_univ z) with ⟨y,rfl⟩ | ⟨y,rfl⟩
    · exact Or.inl ⟨a y, congrArg (fun m => m y) h₁⟩
    exact Or.inr ⟨y,rfl⟩
  exact Or.inl ⟨w z, congrArg (fun m => m z) h₂⟩

end Bubble

end WP.AlgebraicGeometry.MarkedCurves.SepTree
