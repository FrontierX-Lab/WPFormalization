import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.CategoryTheory.Yoneda

/-! Simultaneous section equalities on a finite set of ordered marks. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

universe u v w

namespace WP.AlgebraicGeometry

variable {S : Scheme.{u}} {Y X : Over S} [IsSeparated X.hom] {ι : Type v} (a b : ι → (Y ⟶ X))

private theorem exists_closedEqualities (s : Finset ι) :
    ∃ (Z : Over S) (j : Z ⟶ Y), IsClosedImmersion j.left ∧
      ∀ (T : Over S) (f : T ⟶ Y),
        (∃ k : T ⟶ Z, k ≫ j = f) ↔ ∀ i ∈ s, f ≫ a i = f ≫ b i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨Y, 𝟙 Y, ?_, fun T f => ⟨fun _ _ hi => (Finset.notMem_empty _ hi).elim,
      fun _ => ⟨f, Category.comp_id _⟩⟩⟩
    exact inferInstanceAs (IsClosedImmersion (𝟙 Y.left))
  | @insert i s _ ih =>
    obtain ⟨Z, j, hj, h⟩ := ih
    let e := equalizer.ι (j ≫ a i) (j ≫ b i)
    have he : e ≫ j ≫ a i = e ≫ j ≫ b i := equalizer.condition _ _
    refine ⟨_, e ≫ j, ?_, ?_⟩
    · change IsClosedImmersion (e.left ≫ j.left)
      infer_instance
    intro T f
    constructor
    · rintro ⟨l, rfl⟩ k hk
      rcases Finset.mem_insert.mp hk with rfl | hk
      · simpa only [Category.assoc] using congrArg (fun g => l ≫ g) he
      · exact (h T _).mp ⟨l ≫ e, Category.assoc _ _ _⟩ k hk
    · intro hf
      obtain ⟨k, hk⟩ := (h T f).mpr (fun l hl => hf l (Finset.mem_insert_of_mem hl))
      have hi : k ≫ j ≫ a i = k ≫ j ≫ b i := by
        rw [← Category.assoc, ← Category.assoc, hk]
        exact hf i (Finset.mem_insert_self _ _)
      refine ⟨equalizer.lift k hi, ?_⟩
      rw [← Category.assoc]
      exact (congrArg (fun g => g ≫ j) (equalizer.lift_ι k hi)).trans hk

/-- The locus on which every ordered pair of sections agrees is a closed subscheme.
The factorization criterion applies over every test scheme, including nonreduced ones. -/
theorem exists_actualMarkedParameterClosedConditions [Finite ι] :
    ∃ (Z : Over S) (j : Z ⟶ Y), IsClosedImmersion j.left ∧
      ∀ (T : Over S) (f : T ⟶ Y),
        (∃ k : T ⟶ Z, k ≫ j = f) ↔ ∀ i, f ≫ a i = f ≫ b i := by
  let := Fintype.ofFinite ι
  simpa only [Finset.mem_univ, true_implies] using exists_closedEqualities a b Finset.univ

end WP.AlgebraicGeometry

namespace WP.AlgebraicGeometry

variable {C : Type u} [Category.{v} C] {D : Type w} [Category* D] (U : D ⥤ C)
    (P : Cᵒᵖ ⥤ Type v) {Y Z : C} (j : Z ⟶ Y) [Mono j]
    (r : U.op ⋙ P ⟶ U.op ⋙ yoneda.obj Y)

/-- Factoring every test point through a fixed subobject gives a natural factorization. -/
theorem exists_actualReadoutOverSubobject
    (h : ∀ (T : D) (x : P.obj (op (U.obj T))), ∃ k : U.obj T ⟶ Z, k ≫ j = r.app (op T) x) :
    ∃ e : U.op ⋙ P ⟶ U.op ⋙ yoneda.obj Z,
      ∀ (T : D) (x : P.obj (op (U.obj T))), e.app (op T) x ≫ j = r.app (op T) x := by
  classical
  choose e he using h
  refine ⟨{ app := fun T => ↾fun x => e T.unop x, naturality := ?_ }, he⟩
  intro T V f
  apply ConcreteCategory.hom_ext
  intro x
  change e V.unop (P.map (U.map f.unop).op x) = U.map f.unop ≫ e T.unop x
  apply (cancel_mono j).mp
  rw [he, Category.assoc, he]
  exact r.naturality_apply f x

end WP.AlgebraicGeometry
