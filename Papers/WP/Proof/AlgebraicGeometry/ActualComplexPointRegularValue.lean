import Papers.WP.Proof.AlgebraicGeometry.ActualMarkedCotangentOnChartSpan
import Papers.WP.Proof.External.Classical.ActualCollisionDivisorIntegrals

/-! Smoothness of the complex value of a regular function follows from
smoothness on finitely many generators. The parameter open may be empty. -/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
open scoped ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves

variable {S : Scheme.{0}} {E : Type} {U : Set E}

def complexPointEval (x : Spec (CommRingCat.of ℂ) ⟶ S) : Γ(S, ⊤) →+* ℂ :=
  (x.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom).hom

def complexGroundScalar (p : S ⟶ Spec (CommRingCat.of ℂ)) : ℂ →+* Γ(S, ⊤) :=
  ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ p.appTop).hom

theorem complexPointEval_scalar {x : Spec (CommRingCat.of ℂ) ⟶ S}
    {p : S ⟶ Spec (CommRingCat.of ℂ)} (h : x ≫ p = 𝟙 _) (c : ℂ) :
    complexPointEval x (complexGroundScalar p c) = c := by
  have he : ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ p.appTop) ≫
      (x.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom) = 𝟙 _ := by
    rw [Category.assoc, ← Category.assoc p.appTop, ← Scheme.Hom.comp_appTop, h,
      Scheme.Hom.id_appTop, Category.id_comp, Iso.inv_hom_id]
  exact ConcreteCategory.congr_hom he c

open Classical in
def complexRegularValue (x : U → (Spec (CommRingCat.of ℂ) ⟶ S)) (r : Γ(S, ⊤)) (y : E) : ℂ :=
  if hy : y ∈ U then complexPointEval (x ⟨y, hy⟩) r else 0

theorem complexRegularValue_on (x : U → (Spec (CommRingCat.of ℂ) ⟶ S)) (r : Γ(S, ⊤))
    {y : E} (hy : y ∈ U) : complexRegularValue x r y = complexPointEval (x ⟨y, hy⟩) r := by
  simp only [complexRegularValue, dite_eq_left hy]

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

structure ComplexPointChart (p : S ⟶ Spec (CommRingCat.of ℂ)) (U : Set E) where
  point : U → (Spec (CommRingCat.of ℂ) ⟶ S)
  overBase : ∀ y, point y ≫ p = 𝟙 _
  gens : Finset Γ(S, ⊤)
  generate : Subring.closure (Set.range (complexGroundScalar p) ∪ (gens : Set Γ(S, ⊤))) = ⊤
  smooth : ∀ r ∈ gens, ContDiffOn ℝ ∞ (complexRegularValue point r) U

namespace ComplexPointChart

variable {p : S ⟶ Spec (CommRingCat.of ℂ)} (X : ComplexPointChart p U)

theorem regular (r : Γ(S, ⊤)) : ContDiffOn ℝ ∞ (complexRegularValue X.point r) U := by
  have hr : r ∈ Subring.closure (Set.range (complexGroundScalar p) ∪ (X.gens : Set Γ(S, ⊤))) :=
    X.generate.symm ▸ Subring.mem_top r
  induction hr using Subring.closure_induction with
  | mem r h =>
    rcases h with ⟨c, rfl⟩ | h
    · exact (contDiffOn_const (c := c)).congr fun y hy =>
        (complexRegularValue_on _ _ hy).trans (complexPointEval_scalar (X.overBase ⟨y, hy⟩) c)
    · exact X.smooth r h
  | zero =>
    exact (contDiffOn_const (c := (0 : ℂ))).congr fun y hy => by
      rw [complexRegularValue_on _ _ hy, map_zero]
  | one =>
    exact (contDiffOn_const (c := (1 : ℂ))).congr fun y hy => by
      rw [complexRegularValue_on _ _ hy, map_one]
  | add a b _ _ ha hb =>
    exact (ha.add hb).congr fun y hy => by simp only [complexRegularValue_on _ _ hy, map_add]
  | neg a _ ha =>
    exact ha.neg.congr fun y hy => by simp only [complexRegularValue_on _ _ hy, map_neg]
  | mul a b _ _ ha hb =>
    exact (ha.mul hb).congr fun y hy => by simp only [complexRegularValue_on _ _ hy, map_mul]

theorem unit_ne_zero (r : Γ(S, ⊤)ˣ) {y : E} (hy : y ∈ U) :
    complexRegularValue X.point r y ≠ 0 := by
  rw [complexRegularValue_on _ _ hy]
  exact (r.isUnit.map (complexPointEval (X.point ⟨y, hy⟩))).ne_zero

end ComplexPointChart

end WP.AlgebraicGeometry.MarkedCurves
