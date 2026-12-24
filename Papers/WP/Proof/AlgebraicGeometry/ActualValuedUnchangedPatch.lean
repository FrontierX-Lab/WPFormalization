import Papers.WP.Proof.AlgebraicGeometry.ActualValuedConicGeneric

/-! Separating marked sections over valuation rings. -/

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

namespace Generic
variable {E M : Scheme.{0}} {i : U ⟶ S} {k : V ⟶ S} {g : Y ⟶ S} {b : M ⟶ E}
    {p : S ⟶ E}

/-- Every pullback of the modification above the specified base morphism is trivial. -/
def Unchanged (p : S ⟶ E) (g : Y ⟶ S) (b : M ⟶ E) : Prop :=
  ∀ {T : Scheme.{0}} (t : T ⟶ S) (m : T ⟶ M), t ≫ p = m ≫ b → IsIso (pullback.snd g t)

theorem compare {f : W ⟶ Y} {l : W ⟶ U} (sq : IsPullback f l g i) {c : T ⟶ S}
    (x : T ⟶ U) (he : x ≫ i = c) (h : IsIso (pullback.snd l x)) :
    IsIso (pullback.snd g c) := by
  subst c
  have e := (IsPullback.of_hasPullback l x).paste_horiz sq
  rw [← e.isoPullback_inv_snd]
  infer_instance

theorem original {f : W ⟶ Y} {l : W ⟶ U} (sq : IsPullback f l g i) [IsIso l]
    {j : U ⟶ M} (h : IsPullback i j p b) : Unchanged p g b := by
  intro T t m he
  exact compare sq (h.lift t m he) (h.lift_fst _ _ _) inferInstance

theorem Unchanged.restrict (h : Unchanged p g b) {f : W ⟶ Y} {l : W ⟶ U}
    (sq : IsPullback f l g i) : Unchanged (i ≫ p) l b := by
  intro T t m he
  have := h (t ≫ i) m (by rw [Category.assoc, he])
  have e := (IsPullback.of_hasPullback l t).paste_horiz sq
  rw [← e.isoPullback_hom_snd]
  infer_instance

theorem Unchanged.comp (h : Unchanged p g b) {f : W ⟶ Y} (h' : Unchanged (g ≫ p) f b) :
    Unchanged p (f ≫ g) b := by
  intro T t m he
  have := h t m he
  have := h' (pullback.fst g t) (pullback.snd g t ≫ m) (by
    rw [← Category.assoc, pullback.condition, Category.assoc, he, Category.assoc])
  have e := (IsPullback.of_hasPullback f (pullback.fst g t)).paste_vert
    (IsPullback.of_hasPullback g t)
  rw [← e.isoPullback_inv_snd]
  infer_instance

private theorem one_open {f : W ⟶ Y} {l : W ⟶ U}
    (sq : IsPullback f l g i) (h : Unchanged (i ≫ p) l b)
    (t : T ⟶ S) (m : T ⟶ M) (he : t ≫ p = m ≫ b) :
    IsIso (pullback.snd (pullback.snd g t) (pullback.fst t i)) := by
  have e := (IsPullback.of_hasPullback (pullback.snd g t) (pullback.fst t i)).paste_horiz
    (IsPullback.of_hasPullback g t)
  have ht := h (pullback.snd t i) (pullback.fst t i ≫ m)
    (by rw [← Category.assoc, ← pullback.condition, Category.assoc, he, Category.assoc])
  have := compare sq (pullback.snd t i) pullback.condition.symm ht
  rw [← e.isoPullback_hom_snd]
  infer_instance

theorem patch [IsOpenImmersion i] [IsOpenImmersion k] {f : Y ⟶ U} (D : Patch i k f)
    (hc : ∀ x, x ∈ Set.range i ∨ x ∈ Set.range k)
    (h : Unchanged (i ≫ p) f b) : Unchanged p D.down b := by
  intro T t m he
  have hc' (x : T) : x ∈ Set.range (pullback.fst t i) ∨ x ∈ Set.range (pullback.fst t k) := by
    change x ∈ (pullback.fst t i).opensRange ∨ x ∈ (pullback.fst t k).opensRange
    rw [Scheme.Hom.opensRange_pullbackFst, Scheme.Hom.opensRange_pullbackFst]
    exact hc (t x)
  apply IsZariskiLocalAtTarget.of_openCover (P := MorphismProperty.isomorphisms Scheme.{0})
    (pairCover (pullback.fst t i) (pullback.fst t k) hc')
  intro a
  change Bool at a
  cases a
  · exact one_open D.inner.flip h t m he
  exact one_open D.outer.flip (p := p) (by intro; intros; infer_instance) t m he

end Generic

end WP.AlgebraicGeometry.MarkedCurves.SepTree
