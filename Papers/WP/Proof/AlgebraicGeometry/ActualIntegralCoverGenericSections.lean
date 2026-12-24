import Papers.WP.Proof.AlgebraicGeometry.ActualIntegralCoverLocalization

/-! The generic localization square on arbitrary affine opens of the target. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.IntegralCover

variable {R K : Type} [CommRing R] [Field K]
    [Algebra R K] [IsFractionRing R K] {X Y D N : Scheme.{0}}

local notation "V" => Spec (CommRingCat.of R)
local notation "k" => Spec (CommRingCat.of K)
local notation "η" => Spec.algebraMap R K

abbrev scalars {R : Type} [CommRing R] (p : D ⟶ Spec (CommRingCat.of R)) (U : D.Opens) :=
  (Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ p.appLE ⊤ U (by simp)

theorem scalars_comp (p : D ⟶ V) (v : N ⟶ D) (U : D.Opens) :
    scalars p U ≫ v.app U = scalars (v ≫ p) (v ⁻¹ᵁ U) := by
  rw [scalars, Category.assoc, Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE]

theorem generic_square {u : Y ⟶ D} {q : Y ⟶ k} {p : D ⟶ V}
    (h : IsPullback u q p (η)) (U : D.Opens) (hU : IsAffineOpen U) :
    IsPushout (scalars p U) (CommRingCat.ofHom (algebraMap R K)) (u.app U)
      (scalars q (u ⁻¹ᵁ U)) := by
  let : Flat (η) := fraction_flat
  have ht : (⊤ : (k).Opens) ≤ (η) ⁻¹ᵁ ⊤ := by simp
  have hx : U ≤ p ⁻¹ᵁ ⊤ := by simp
  have hy : u ⁻¹ᵁ U = u ⁻¹ᵁ U ⊓ q ⁻¹ᵁ ⊤ := by simp
  have hs := isIso_pushoutSection_of_isQuasiSeparated_of_flat_right h ht hx hy
    (isAffineOpen_top _) (isAffineOpen_top _) hU.isCompact hU.isQuasiSeparated
  have hp := (isIso_pushoutSection_iff h ht hx hy).mp hs
  have he : (η).appLE ⊤ ⊤ ht = (η).appTop := (η).appLE_eq_app
  rw [he, u.appLE_eq_app] at hp
  have hr : IsPushout (p.appLE ⊤ U hx) (η).appTop (u.app U)
      (q.appLE ⊤ (u ⁻¹ᵁ U) (by simp)) := hp
  refine hr.of_iso (Scheme.ΓSpecIso (CommRingCat.of R)) (Iso.refl _)
    (Scheme.ΓSpecIso (CommRingCat.of K)) (Iso.refl _) ?_ ?_ ?_ ?_
  · simp [scalars]
  · exact Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (algebraMap R K))
  · simp
  · simp [scalars]

theorem integral_image (f : X ⟶ D) [IsAffineHom f] (U : D.Opens) (hU : IsAffineOpen U) :
    let v := f.toNormalization.appLE (f.fromNormalization ⁻¹ᵁ U) (f ⁻¹ᵁ U)
      (by simp [← Scheme.Hom.comp_preimage])
    letI := (f.app U).hom.toAlgebra
    Function.Injective v ∧
      ∀ x : Γ(X, f ⁻¹ᵁ U), _root_.IsIntegral Γ(D, U) x → ∃ z, v z = x := by
  let _ := (f.app U).hom.toAlgebra
  dsimp only
  rw [← f.normalizationObjIso_hom_val hU]
  have he := ConcreteCategory.bijective_of_isIso (f.normalizationObjIso hU).hom
  constructor
  · exact Subtype.val_injective.comp he.injective
  intro x hx
  obtain ⟨z, hz⟩ := he.surjective ⟨x, hx⟩
  exact ⟨z, congrArg Subtype.val hz⟩

end WP.AlgebraicGeometry.MarkedCurves.IntegralCover
