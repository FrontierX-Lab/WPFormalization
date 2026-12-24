import Papers.WP.Proof.AlgebraicGeometry.ActualIntegralGenericSchemeMapAutomorphism
import Papers.WP.Proof.AlgebraicGeometry.ActualTrinionComponentPushoutExtensions
import Papers.WP.Proof.AlgebraicGeometry.ActualTrinionComponentTwoPointStabilizer
import Papers.WP.Proof.Geometry.Node.ProjectiveLineIntegral

/-! The original rational normalized component still obeys the
three-special-point bound when its actual attaching diagram is a
pushout. The normalization is detected at its genuine generic stalk. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.NonzeroProjectiveLine WP.Geometry.ProjectiveNodeComponents
open WP.Geometry.ProjectiveLineSpecialPoints WP.Geometry.ProjectiveLineGeometry

namespace WP.AlgebraicGeometry.MarkedCurves

variable (K : Type) [Field K] [Infinite K]

private abbrev FieldPoint := Spec (CommRingCat.of K) ⟶ projectiveLine K

private abbrev FixesPair (a b : FieldPoint K) :=
  {e : projectiveLine K ≅ projectiveLine K //
    e.hom ≫ lineStructureMorphism K = lineStructureMorphism K ∧ a ≫ e.hom = a ∧ b ≫ e.hom = b}

set_option maxHeartbeats 1100000 in
-- Generic stalk cancellation distinguishes the extensions without a closed-immersion premise.
/-- The original marked curve cannot have finite automorphisms if all
original automorphisms fixing two points of its actual rational
normalized component extend compatibly to the original curve. -/
theorem finiteMarkedAutomorphisms_preclude_twoPointNormalizedComponent
    {X : Scheme.{0}} {n : ℕ} (q : X ⟶ Spec (CommRingCat.of K))
    (s : Fin n → (Spec (CommRingCat.of K) ⟶ X)) [Finite (MarkedFamilyIso q q s s)]
    (j : projectiveLine K ⟶ X)
    (hGeneric : let _ : IsIntegral (projectiveLine K) := projectiveLine_integral K
      IsIso (j.stalkMap (genericPoint (projectiveLine K))))
    (a b : FieldPoint K) (ha : a ≫ lineStructureMorphism K = 𝟙 _)
    (hb : b ≫ lineStructureMorphism K = 𝟙 _) (hab : a ≠ b)
    (extend : ∀ e : FixesPair K a b,
      ∃ w : MarkedFamilyIso q q s s, j ≫ w.iso.hom = e.val.hom ≫ j) :
    False := by
  let _ : IsIntegral (projectiveLine K) := projectiveLine_integral K
  let _ : IsIso (j.stalkMap (genericPoint (projectiveLine K))) := hGeneric
  let _ : IsProper (lineStructureMorphism K) :=
    WP.Geometry.ProjectiveLineRigidity.lineStructure_proper K
  let _ : Infinite (FixesPair K a b) :=
    actualProjectiveLine_twoPointStabilizer_infinite K a b ha hb hab
  let F (e : FixesPair K a b) := (extend e).choose
  have hInjective : Function.Injective F := by
    intro u v h
    apply Subtype.ext
    apply actualIntegralGenericSchemeMap_cancel_automorphisms (lineStructureMorphism K) j
      u.val v.val u.property.1 v.property.1
    calc
      u.val.hom ≫ j = j ≫ (F u).iso.hom := (extend u).choose_spec.symm
      _ = j ≫ (F v).iso.hom := congrArg (fun w => j ≫ w.iso.hom) h
      _ = v.val.hom ≫ j := (extend v).choose_spec
  let _ : Finite (FixesPair K a b) := Finite.of_injective F hInjective
  exact _root_.not_finite (FixesPair K a b)

set_option maxHeartbeats 1000000 in
-- Extend on the literal original attaching pushout, fixing the other piece and all ordered marks.
/-- If the actual normalized projective-line component is attached by
a scheme pushout, its attachment and marked points cannot all be
carried by two original rational points of that normalized component. -/
theorem finiteMarkedAutomorphisms_preclude_twoPointNormalizedComponentPushout
    {W B X : Scheme.{0}} {n : ℕ}
    (q : X ⟶ Spec (CommRingCat.of K))
    (s : Fin n → (Spec (CommRingCat.of K) ⟶ X)) [Finite (MarkedFamilyIso q q s s)]
    (i : W ⟶ projectiveLine K) (k : W ⟶ B) (j : projectiveLine K ⟶ X) (l : B ⟶ X)
    (square : IsPushout i k j l) (hOver : j ≫ q = lineStructureMorphism K)
    (hGeneric : let _ : IsIntegral (projectiveLine K) := projectiveLine_integral K
      IsIso (j.stalkMap (genericPoint (projectiveLine K))))
    (a b : FieldPoint K) (ha : a ≫ lineStructureMorphism K = 𝟙 _)
    (hb : b ≫ lineStructureMorphism K = 𝟙 _) (hab : a ≠ b)
    {ι : Type} (v : ι → FieldPoint K)
    (hAttach : ∀ u, v u = a ∨ v u = b)
    (E : (∐ fun _ : ι ↦ Spec (CommRingCat.of K)) ≅ W) (hE : E.hom ≫ i = Sigma.desc v)
    (hMarks : ∀ m, a ≫ j = s m ∨ b ≫ j = s m ∨
      ∃ y : Spec (CommRingCat.of K) ⟶ B, y ≫ l = s m) : False := by
  apply finiteMarkedAutomorphisms_preclude_twoPointNormalizedComponent
    K q s j hGeneric a b ha hb hab
  intro e
  apply exists_markedFamilyAutomorphism_of_componentPushout i k j l square q s e.val
    (by rw [hOver, e.property.1])
  · apply (cancel_epi E.hom).mp
    rw [← Category.assoc, hE]
    apply Sigma.hom_ext
    intro u
    rw [← Category.assoc, Sigma.ι_comp_desc]
    rcases hAttach u with h | h
    · rw [h, e.property.2.1]
    · rw [h, e.property.2.2]
  · intro m
    rcases hMarks m with h | h | h
    · exact Or.inl ⟨a, h, e.property.2.1⟩
    · exact Or.inl ⟨b, h, e.property.2.2⟩
    · exact Or.inr h

end WP.AlgebraicGeometry.MarkedCurves
