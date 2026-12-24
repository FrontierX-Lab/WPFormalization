import Papers.WP.Proof.AlgebraicGeometry.ActualPencilComparisonBijection

/-! Restriction of two simultaneous infinitesimal directions to an arbitrary linear functional. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Module
open WP.Geometry.Prestable
open scoped TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves.PencilLift.Comparison

open PencilGrad Variation


open WP.AlgebraicGeometry.CurveGenus TrivSqZeroExt
open scoped DualNumber

variable {X Y Z : Scheme.{0}} {q : X ⟶ Spec (CommRingCat.of ℂ)}
    {p : Y ⟶ Spec (CommRingCat.of ℂ[ε])} {t : Z ⟶ Spec (CommRingCat.of Two)}
    {j : Y ⟶ X} {k : Z ⟶ X}
    (H : IsPullback j p q (Spec.algebraMap ℂ ℂ[ε]))
    (G : IsPullback k t q (Spec.algebraMap ℂ Two))
    {U : X.Opens} (hU : IsAffineOpen U)

abbrev Direction := (ℂ × ℂ) →ₗ[ℂ] ℂ

def along (L : Direction) : Y ⟶ Z :=
  G.lift j (p ≫ specArrow (TrivSqZeroExt.map L)) (by rw [Category.assoc, specArrow_over, H.w])

theorem along_base (L : Direction) : along H G L ≫ k = j := G.lift_fst _ _ _

theorem along_down (L : Direction) :
    along H G L ≫ t = p ≫ specArrow (TrivSqZeroExt.map L) := G.lift_snd _ _ _

theorem along_le (L : Direction) (U : X.Opens) :
    j ⁻¹ᵁ U ≤ along H G L ⁻¹ᵁ (k ⁻¹ᵁ U) := by
  rw [← Scheme.Hom.comp_preimage, along_base]

abbrev restrictDir (L : Direction) (U : X.Opens) :=
  (along H G L).appLE (k ⁻¹ᵁ U) (j ⁻¹ᵁ U) (along_le H G L U)

theorem restrictDir_base (L : Direction) (x : Γ(X, U)) :
    restrictDir H G L U (k.app U x) = j.app U x := by
  have he : k.app U ≫ restrictDir H G L U = j.app U := by
    rw [restrictDir, k.app_eq_appLE, Scheme.Hom.appLE_comp_appLE]
    have h (f : Y ⟶ X) (e : f = j) (a : j ⁻¹ᵁ U ≤ f ⁻¹ᵁ U) :
        f.appLE U (j ⁻¹ᵁ U) a = j.app U := by subst f; exact j.appLE_eq_app
    exact h _ (along_base H G L) _
  exact ConcreteCategory.congr_hom he x

theorem restrictDir_const (L : Direction) (U : X.Opens) (x : Two) :
    restrictDir H G L U (affineGroundConstants t (k ⁻¹ᵁ U) x) =
      affineGroundConstants p (j ⁻¹ᵁ U) (TrivSqZeroExt.map L x) := by
  let _ : Algebra Two ℂ[ε] := (TrivSqZeroExt.map L).toRingHom.toAlgebra
  have h := affineGroundConstants_app t p (along H G L) (along_down H G L) (k ⁻¹ᵁ U)
  have he := congrArg (· ≫ Y.presheaf.map (homOfLE (along_le H G L U)).op) h
  rw [Category.assoc, Category.assoc, affineGroundConstants_restrict] at he
  exact ConcreteCategory.congr_hom he x

theorem expand_const (x : ℂ[ε]) (y : Γ(X, U)) :
    affineGroundConstants p (j ⁻¹ᵁ U) x * j.app U y =
      jet H hU (affineGroundConstants q U x.fst * y) (affineGroundConstants q U x.snd * y) := by
  have e (z : ℂ) : j.app U (affineGroundConstants q U z) =
      affineGroundConstants p (j ⁻¹ᵁ U) (algebraMap ℂ ℂ[ε] z) :=
    ConcreteCategory.congr_hom (affineGroundConstants_app q p j H.w U) z
  have hx : algebraMap ℂ ℂ[ε] x.fst + algebraMap ℂ ℂ[ε] x.snd * ε = x := by
    apply TrivSqZeroExt.ext
    · rw [fst_add, fst_mul, DualNumber.fst_eps, mul_zero, add_zero]; rfl
    · rw [snd_add, DualNumber.snd_mul, DualNumber.snd_eps, DualNumber.fst_eps,
        mul_one, mul_zero, add_zero]
      exact zero_add _
  rw [jet_eq, map_mul, map_mul, e, e]
  conv_lhs => rw [← hx, map_add, map_mul]
  ring

end WP.AlgebraicGeometry.MarkedCurves.PencilLift.Comparison
