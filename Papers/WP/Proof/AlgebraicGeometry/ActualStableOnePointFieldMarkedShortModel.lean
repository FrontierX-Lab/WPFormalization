import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointOriginalShortFieldMapIso
import Papers.WP.Proof.AlgebraicGeometry.ActualStableOnePointNoetherianMarkedShortMorphism
import Papers.WP.Proof.AlgebraicGeometry.ActualStableOnePointNotCuspOverField

/-! The actual stable one-pointed genus-one curve over a field has a punctured short model. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective

namespace WP.AlgebraicGeometry.MarkedCurves

open WeierstrassProjective

variable {K : Type} [Field K] [Algebra ℚ K]

/-- The original stable marked curve over a rational field is isomorphic over that field and
at its original marking to a genuine noncuspidal projective short cubic. -/
theorem exists_actualStableOnePointField_puncturedMarkedShortModel
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of K)) 1 1) :
    ∃ (A B : K) (E : F.prestable.curve ≅ projectiveCurve K A B),
      E.hom ≫ toBase K A B = F.prestable.projection ∧
        F.prestable.marks 0 ≫ E.hom = mark K A B ∧ (A ≠ 0 ∨ B ≠ 0) := by
  let : CharZero K := charZero_of_injective_ringHom (algebraMap ℚ K).injective
  obtain ⟨A, B, f, V, hBase, hMark, hV, e, hRestrict⟩ :=
    exists_actualStableOnePointNoetherian_markedShortMorphism F
  have hNonempty : (V : Set F.prestable.curve).Nonempty := by
    let : IsDomain (zChartAlgebra A B) := zChartAlgebra_isDomain K A B
    let d := zChartEquiv K A B
    let : IsDomain (chartRing K A B 2) := Function.Injective.isDomain d.toRingHom d.injective
    let E₀ := Proj.basicOpenIsoSpec (grading K A B) (variableClass K A B 2)
      (variableClass_degree_one K A B 2) Nat.zero_lt_one
    let z : Spec (CommRingCat.of (chartRing K A B 2)) := Classical.choice inferInstance
    let x := e.inv (E₀.inv z)
    exact ⟨x.val, x.property⟩
  let : IsIso f :=
    actualStableOnePoint_shortProjectiveMap_isIso_of_markedComplementIso F A B
      f hBase V hV hNonempty e hRestrict
  have hp : ∃ E : F.prestable.curve ≅ projectiveCurve K A B,
      E.hom ≫ toBase K A B = F.prestable.projection ∧
        F.prestable.marks 0 ≫ E.hom = mark K A B := ⟨asIso f, hBase, hMark⟩
  have hNoncuspidal : A ≠ 0 ∨ B ≠ 0 := by
    by_contra! h
    obtain ⟨hA, hB⟩ := h
    rw [hA, hB] at hp
    obtain ⟨E, hGround, hSection⟩ := hp
    exact actualStableOnePoint_not_markedIso_cuspidal_overField F E hGround hSection
  exact ⟨A, B, asIso f, hBase, hMark, hNoncuspidal⟩

end WP.AlgebraicGeometry.MarkedCurves
