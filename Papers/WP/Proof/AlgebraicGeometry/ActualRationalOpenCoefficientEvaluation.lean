import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteReducedSectionInterpolation

/-! Evaluation of actual open coefficients at genuine rational points,
with exact compatibility with arbitrary actual scheme maps. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open WP.Geometry.GroundSections

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K]

/-- An actual field-valued evaluation of an open coefficient is the
map of sections on the literal original rational point. -/
abbrev actualRationalOpenCoefficientEvaluation {X : Scheme.{0}}
    (p : Spec (CommRingCat.of K) ⟶ X) {U : X.Opens} (hp : ⊤ ≤ p ⁻¹ᵁ U) :
    Γ(X, U) ⟶ CommRingCat.of K :=
  p.appLE U ⊤ hp ≫ (Scheme.ΓSpecIso (CommRingCat.of K)).hom

/-- Containment of the rational point in the original frame implies
containment of the whole actual spectrum of its field. -/
theorem actualRationalPoint_top_le_preimage {X : Scheme.{0}}
    (p : Spec (CommRingCat.of K) ⟶ X) {U : X.Opens}
    (h : p (IsLocalRing.closedPoint K) ∈ U) : ⊤ ≤ p ⁻¹ᵁ U := by
  intro x _
  rw [show x = IsLocalRing.closedPoint K from Subsingleton.elim _ _]
  exact h

/-- Evaluating an exact open coefficient after an actual map of schemes
is evaluation at the original composite point. -/
theorem actualRationalOpenCoefficientEvaluation_appLE {X Y : Scheme.{0}}
    (f : Y ⟶ X) (p : Spec (CommRingCat.of K) ⟶ Y)
    {U : X.Opens} {V : Y.Opens} (h : V ≤ f ⁻¹ᵁ U)
    (hp : ⊤ ≤ p ⁻¹ᵁ V) (hq : ⊤ ≤ (p ≫ f) ⁻¹ᵁ U) (a : Γ(X, U)) :
    actualRationalOpenCoefficientEvaluation p hp (f.appLE U V h a) =
      actualRationalOpenCoefficientEvaluation (p ≫ f) hq a := by
  have he : f.appLE U V h ≫ actualRationalOpenCoefficientEvaluation p hp =
      actualRationalOpenCoefficientEvaluation (p ≫ f) hq := by
    unfold actualRationalOpenCoefficientEvaluation
    rw [← Category.assoc, Scheme.Hom.appLE_comp_appLE]
  exact ConcreteCategory.congr_hom he a

/-- These actual evaluations agree when their original point maps agree. -/
theorem actualRationalOpenCoefficientEvaluation_congr {X : Scheme.{0}}
    {p p' : Spec (CommRingCat.of K) ⟶ X} (h : p = p') {U : X.Opens}
    (hp : ⊤ ≤ p ⁻¹ᵁ U) (hp' : ⊤ ≤ p' ⁻¹ᵁ U) :
    actualRationalOpenCoefficientEvaluation p hp =
      actualRationalOpenCoefficientEvaluation p' hp' := by
  subst p'
  rfl

section

variable [IsAlgClosed K] {X : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of K))
  [LocallyOfFiniteType q] [Finite ↥X] [IsReduced X] (U : X.Opens)

private local instance finiteOpen : Finite ↥U.toScheme :=
  Finite.of_injective Subtype.val Subtype.val_injective

omit [IsReduced X] in
private theorem openRationalPoint_comp (x : U) :
    finiteReducedScheme_rationalPoint (U.ι ≫ q) x ≫ U.ι =
      finiteReducedScheme_rationalPoint q x.val := by
  apply ext_of_apply_closedPoint_eq q
  · rw [Category.assoc, finiteReducedScheme_rationalPoint_ground]
  · exact finiteReducedScheme_rationalPoint_ground q x.val
  · rw [Scheme.Hom.comp_apply, finiteReducedScheme_rationalPoint_apply,
      finiteReducedScheme_rationalPoint_apply]
    rfl

omit [IsAlgClosed K] [LocallyOfFiniteType q] [Finite ↥X] [IsReduced X] in
private theorem openIncl_appLE_top :
    U.ι.appLE U ⊤ (by rw [U.ι_preimage_self]) = U.topIso.inv := by
  unfold Scheme.Hom.appLE
  rw [Scheme.Opens.ι_app_self]
  change X.presheaf.map _ ≫ X.presheaf.map _ = _
  rw [← Functor.map_comp]
  rfl

omit [IsReduced X] in
private theorem openRationalPoint_evaluation (x : U) (a : Γ(X, U)) :
    let p := finiteReducedScheme_rationalPoint q x.val
    actualRationalOpenCoefficientEvaluation p
      (actualRationalPoint_top_le_preimage p (by
        rw [finiteReducedScheme_rationalPoint_apply]
        exact x.property)) a =
    evaluation (finiteReducedScheme_rationalPoint (U.ι ≫ q) x) (U.topIso.inv a) := by
  dsimp only
  let p := finiteReducedScheme_rationalPoint (U.ι ≫ q) x
  have hp : p ≫ U.ι = finiteReducedScheme_rationalPoint q x.val := openRationalPoint_comp q U x
  have h := actualRationalOpenCoefficientEvaluation_appLE U.ι p
    (show (⊤ : U.toScheme.Opens) ≤ U.ι ⁻¹ᵁ U by rw [U.ι_preimage_self])
    (show (⊤ : (Spec (CommRingCat.of K)).Opens) ≤ p ⁻¹ᵁ ⊤ from le_top)
    (show ⊤ ≤ (p ≫ U.ι) ⁻¹ᵁ U by
      have ht : U.ι ⁻¹ᵁ U = ⊤ := U.ι_preimage_self
      rw [Scheme.Hom.comp_preimage, ht, p.preimage_top]) a
  rw [openIncl_appLE_top] at h
  have he : p.appLE ⊤ ⊤ le_top = p.appTop := rfl
  change (p.appLE ⊤ ⊤ le_top ≫ (Scheme.ΓSpecIso _).hom) (U.topIso.inv a) = _ at h
  rw [he] at h
  unfold WP.Geometry.GroundSections.evaluation
  rw [actualRationalOpenCoefficientEvaluation_congr hp] at h
  exact h.symm

/-- Original open coefficients on an actual finite reduced scheme
are uniquely specified by their original rational values. -/
theorem actualFiniteReducedScheme_openSection_existsUnique_evaluation (v : U → K) :
    ∃! a : Γ(X, U), ∀ x : U,
      let p := finiteReducedScheme_rationalPoint q x.val
      actualRationalOpenCoefficientEvaluation p
        (actualRationalPoint_top_le_preimage p (by
          rw [finiteReducedScheme_rationalPoint_apply]
          exact x.property)) a = v x := by
  obtain ⟨s, hs⟩ := actualFiniteReducedScheme_section_exists_evaluation (U.ι ≫ q) v
  let a := U.topIso.hom s
  have ha (x : U) : evaluation (finiteReducedScheme_rationalPoint (U.ι ≫ q) x)
      (U.topIso.inv a) = v x := by
    change evaluation _ (U.topIso.inv (U.topIso.hom s)) = _
    rw [Iso.hom_inv_id_apply, hs]
  refine ⟨a, fun x => (openRationalPoint_evaluation q U x a).trans (ha x), ?_⟩
  intro b hb
  apply actualFiniteReducedScheme_openSection_ext q U
  intro _ x
  exact (openRationalPoint_evaluation q U x b).symm.trans ((hb x).trans (ha x).symm)

end

end WP.AlgebraicGeometry.MarkedCurves
