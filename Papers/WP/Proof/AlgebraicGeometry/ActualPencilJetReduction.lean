import Papers.WP.Proof.AlgebraicGeometry.ActualPencilDualRestrictions
import Papers.WP.Proof.AlgebraicGeometry.ActualGroundModulePullbackSections

/-! Specialization of jets on the given section of the first-order family. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Module
open WP.AlgebraicGeometry.CurveGenus
open scoped TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves.PencilLift.Variation

open TrivSqZeroExt
open scoped DualNumber
variable {K : Type} [Field K] {X Y : Scheme.{0}}
    {q : X ⟶ Spec (CommRingCat.of K)} {p : Y ⟶ Spec (CommRingCat.of K[ε])}
    {j : Y ⟶ X} (H : IsPullback j p q (Spec.map (CommRingCat.ofHom (algebraMap K K[ε]))))

def origin (K : Type) [Field K] : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of K[ε]) :=
  Spec.map (CommRingCat.ofHom (fstHom K K K).toRingHom)

variable {i : X ⟶ Y} (hi : i ≫ j = 𝟙 X) (hp : i ≫ p = q ≫ origin K)

include hi in
theorem retract_preimage (U : X.Opens) : i ⁻¹ᵁ (j ⁻¹ᵁ U) = U := by
  rw [← Scheme.Hom.comp_preimage, hi]
  rfl

include hi in
theorem retract_app (U : X.Opens) (x : Γ(X, U)) :
    i.appLE _ U (retract_preimage hi U).ge (j.app U x) = x := by
  have e : j.app U ≫ i.appLE _ U (retract_preimage hi U).ge = 𝟙 _ := by
    rw [j.app_eq_appLE, Scheme.Hom.appLE_comp_appLE]
    have ha (f : X ⟶ X) (hf : f = 𝟙 X) (h : U ≤ f ⁻¹ᵁ U) :
        f.appLE U U h = 𝟙 _ := by
      subst f
      exact (Scheme.Hom.appLE_eq_app (𝟙 X) (U := U)).trans (Scheme.Hom.id_app U)
    exact ha _ hi _
  exact ConcreteCategory.congr_hom e x

include hp in
theorem retract_eps (W : Y.Opens) (U : X.Opens) (he : U ≤ i ⁻¹ᵁ W) :
    i.appLE _ U he (affineGroundConstants p W ε) = 0 := by
  let _ : Algebra K[ε] K := (fstHom K K K).toRingHom.toAlgebra
  have hc := affineGroundConstants_app p q i hp W
  have hc' := congrArg (· ≫ X.presheaf.map (homOfLE he).op) hc
  rw [Category.assoc, Category.assoc, affineGroundConstants_restrict] at hc'
  have hm := ConcreteCategory.congr_hom hc' ε
  change i.appLE _ U he (affineGroundConstants p W ε) =
    affineGroundConstants q U (ε : K[ε]).fst at hm
  rw [hm, DualNumber.fst_eps, map_zero]

include hp in
theorem jet_reduce {U : X.Opens} (hu : IsAffineOpen U) (x u : Γ(X, U)) :
    i.appLE _ U (retract_preimage hi U).ge (jet H hu x u) = x := by
  rw [jet_eq, map_add, map_mul, retract_app hi, retract_eps hp, mul_zero, add_zero]

theorem jet_inj {U : X.Opens} (hu : IsAffineOpen U) (x : Γ(X, U)) :
    Function.Injective (jet H hu x) := by
  intro a b h
  exact congrArg TrivSqZeroExt.snd ((expand H hu).injective h)

include hp in
theorem jet_of_reduce {U : X.Opens} (hu : IsAffineOpen U) (x : Γ(X, U)) (y : Γ(Y, j ⁻¹ᵁ U))
    (hy : i.appLE _ U (retract_preimage hi U).ge y = x) : ∃ u, y = jet H hu x u := by
  obtain ⟨⟨a, u⟩, rfl⟩ := (expand H hu).surjective y
  change i.appLE _ U (retract_preimage hi U).ge (jet H hu a u) = x at hy
  rw [jet_reduce H hi hp] at hy
  subst a
  exact ⟨u, rfl⟩

end WP.AlgebraicGeometry.MarkedCurves.PencilLift.Variation
