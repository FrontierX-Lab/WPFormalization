import Papers.WP.Proof.AlgebraicGeometry.ActualComplexEtaleLift
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexPointRegularValue

/-! On affine schemes the analytic implicit branch is a branch of actual
complex points. The uniqueness statement allows every change of parameter. -/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {S T : Scheme.{0}}

abbrev Point (X : Scheme.{0}) := Spec (CommRingCat.of ℂ) ⟶ X

theorem eval_comp (f : T ⟶ S) (t : Point T) :
    (complexPointEval t).comp f.appTop.hom = complexPointEval (t ≫ f) := by
  unfold complexPointEval
  rw [Scheme.Hom.comp_appTop, Category.assoc]
  rfl

theorem point_toSpec (t : Point T) :
    t ≫ T.toSpecΓ = Spec.map (CommRingCat.ofHom (complexPointEval t)) := by
  change t ≫ T.toSpecΓ = Spec.map (t.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom)
  rw [Scheme.toSpecΓ_naturality, Spec.map_comp, SpecMap_ΓSpecIso_hom]

theorem eval_injective [IsAffine T] :
    Function.Injective (complexPointEval (S := T)) := by
  intro t u h
  apply (cancel_mono T.toSpecΓ).mp
  rw [point_toSpec, point_toSpec, h]

def ofEval [IsAffine T] (w : Γ(T, ⊤) →+* ℂ) : Point T :=
  Spec.map (CommRingCat.ofHom w) ≫ T.isoSpec.inv

theorem eval_ofEval [IsAffine T] (w : Γ(T, ⊤) →+* ℂ) :
    complexPointEval (ofEval w) = w := by
  have h := point_toSpec (ofEval w)
  rw [ofEval, Category.assoc, ← Scheme.isoSpec_hom, Iso.inv_hom_id, Category.comp_id] at h
  exact congrArg CommRingCat.Hom.hom (Spec.map_injective h.symm)

def AnalyticPoints (a : E → Point S) (x : E) : Prop :=
  RegularNear (fun z => complexPointEval (a z)) x

structure PointLift (f : T ⟶ S) (a : E → Point S) (x : E)
    (t : Point T) (b : E → Point T) : Prop where
  at_center : b x = t
  projects : ∀ᶠ z in 𝓝 x, b z ≫ f = a z
  analytic : AnalyticPoints b x
  unique : ∀ {Y : Type} {l : Filter Y} {p : Y → E} {c : Y → Point T},
    Tendsto p l (𝓝 x) →
    (∀ s, Tendsto (fun y => complexPointEval (c y) s) l (𝓝 (complexPointEval t s))) →
    (∀ᶠ y in l, c y ≫ f = a (p y)) → ∀ᶠ y in l, c y = b (p y)

theorem affine_lift [CompleteSpace E] [IsAffine S] [IsAffine T]
    (f : T ⟶ S) [Etale f] {a : E → Point S} {x : E}
    (ha : AnalyticPoints a x) {t : Point T} (ht : t ≫ f = a x) :
    ∃ b : E → Point T, PointLift f a x t b := by
  let _ : Algebra Γ(S, ⊤) Γ(T, ⊤) := f.appTop.hom.toAlgebra
  let _ : Algebra.Etale Γ(S, ⊤) Γ(T, ⊤) :=
    HasRingHomProperty.appTop (P := @Etale) f inferInstance
  have hw : (complexPointEval t).comp (algebraMap Γ(S, ⊤) Γ(T, ⊤)) = complexPointEval (a x) :=
    (eval_comp f t).trans (congrArg complexPointEval ht)
  obtain ⟨b, hb⟩ := etale_lift (a := fun z => complexPointEval (a z)) ha hw
  refine ⟨fun z => ofEval (b z), ?_, ?_, ?_, ?_⟩
  · apply eval_injective
    rw [eval_ofEval, hb.at_center]
  · filter_upwards [hb.over] with z hz
    apply eval_injective
    rw [← eval_comp, eval_ofEval]
    exact hz
  · unfold AnalyticPoints
    simp only [eval_ofEval]
    exact hb.analytic
  · intro Y l p c hp hc h
    have h' : ∀ᶠ y in l,
        (complexPointEval (c y)).comp (algebraMap Γ(S, ⊤) Γ(T, ⊤)) =
          complexPointEval (a (p y)) := by
      filter_upwards [h] with y hy
      exact (eval_comp f (c y)).trans (congrArg complexPointEval hy)
    filter_upwards [hb.unique hp hc h'] with y hy
    apply eval_injective
    rw [eval_ofEval]
    exact hy

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale
