import Papers.WP.Proof.AlgebraicGeometry.ActualIntegralCoverFibreRing

/-! Affine sections on arbitrary fibres of a model over a valuation ring. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.IntegralCover

open scoped TensorProduct

variable {R L : Type} [CommRing R] [Field L] [Algebra R L]
    {A T : CommRingCat.{0}} {Y D : Scheme.{0}}
local notation "V" => Spec (CommRingCat.of R)
local notation "k" => Spec (CommRingCat.of L)
local notation "η" => Spec.algebraMap R L

theorem fibre_square {u : Y ⟶ D} {q : Y ⟶ k} {p : D ⟶ V}
    (h : IsPullback u q p (η)) (U : D.Opens) (hU : IsAffineOpen U) :
    IsPushout (scalars p U) (CommRingCat.ofHom (algebraMap R L)) (u.app U)
      (scalars q (u ⁻¹ᵁ U)) := by
  have ht : (⊤ : (k).Opens) ≤ (η) ⁻¹ᵁ ⊤ := by simp
  have hx : U ≤ p ⁻¹ᵁ ⊤ := by simp
  have hy : u ⁻¹ᵁ U = u ⁻¹ᵁ U ⊓ q ⁻¹ᵁ ⊤ := by simp
  have hs := isIso_pushoutSection_of_isAffineOpen h ht hx hy
    (isAffineOpen_top _) (isAffineOpen_top _) hU
  have hp := (isIso_pushoutSection_iff h ht hx hy).mp hs
  have he : (η).appLE ⊤ ⊤ ht = (η).appTop := (η).appLE_eq_app
  rw [he, u.appLE_eq_app] at hp
  have hr : IsPushout (p.appLE ⊤ U hx) (η).appTop (u.app U)
      (q.appLE ⊤ (u ⁻¹ᵁ U) (by simp)) := hp
  refine hr.of_iso (Scheme.ΓSpecIso (CommRingCat.of R)) (Iso.refl _)
    (Scheme.ΓSpecIso (CommRingCat.of L)) (Iso.refl _) ?_ ?_ ?_ ?_
  · simp [scalars]
  · exact Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (algebraMap R L))
  · simp
  · simp [scalars]

variable [IsDomain R] [ValuationRing R] (K : Type) [Field K] [Algebra R K]
    [IsFractionRing R K] [IsAlgClosed K]

include K in
theorem reduced_pushout (e : CommRingCat.of R ⟶ A) (u : A ⟶ T)
    (t : CommRingCat.of L ⟶ T)
    (hp : IsPushout e (CommRingCat.ofHom (algebraMap R L)) u t)
    (h : ∀ p : Ideal R, p.IsPrime → (p.map e.hom).IsRadical) :
    _root_.IsReduced T := by
  let _ := e.hom.toAlgebra
  let _ := u.hom.toAlgebra
  let _ := t.hom.toAlgebra
  let _ := (u.hom.comp e.hom).toAlgebra
  have : IsScalarTower R A T := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower R L T := IsScalarTower.of_algebraMap_eq'
    (congrArg CommRingCat.Hom.hom hp.w)
  have : Algebra.IsPushout R A L T := CommRingCat.isPushout_iff_isPushout.mp hp
  have : Algebra.IsPushout R L A T := .symm inferInstance
  have : _root_.IsReduced (L ⊗[R] A) := reduced_field K L h
  exact isReduced_of_injective _ (Algebra.IsPushout.equiv R L A T).symm.injective


end WP.AlgebraicGeometry.MarkedCurves.IntegralCover
