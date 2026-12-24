import Papers.WP.Proof.AlgebraicGeometry.ActualIntegralCoverFibreSquare

/-! The fibre ideals on every normalized chart are radical. -/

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



private theorem app_equation {f g : X ⟶ Y} (he : f = g) {U : Y.Opens} {W : X.Opens}
    {h : W ≤ f ⁻¹ᵁ U} {h' : W ≤ g ⁻¹ᵁ U} : f.appLE U W h = g.appLE U W h' := by
  subst g
  rfl

omit [IsFractionRing R K] in
private theorem scalar_equation (p : D ⟶ V) (F : X ⟶ D) [IsAffineHom F] (π : X ⟶ k)
    (he : F ≫ p = π ≫ η) (U : D.Opens) :
    scalars (F.fromNormalization ≫ p) (F.fromNormalization ⁻¹ᵁ U) ≫
      F.toNormalization.appLE (F.fromNormalization ⁻¹ᵁ U) (F ⁻¹ᵁ U)
        (by simp [← Scheme.Hom.comp_preimage]) =
    CommRingCat.ofHom (algebraMap R K) ≫ scalars π (F ⁻¹ᵁ U) := by
  have ht : (⊤ : (k).Opens) ≤ (η) ⁻¹ᵁ ⊤ := by simp
  have htop : (η).appTop = (η).appLE ⊤ ⊤ ht := (η).appLE_eq_app.symm
  rw [scalars, scalars, Category.assoc, Scheme.Hom.appLE_comp_appLE,
    ← Category.assoc (CommRingCat.ofHom (algebraMap R K)),
    Scheme.ΓSpecIso_inv_naturality, Category.assoc]
  change _ = _ ≫ (η).appTop ≫ _
  rw [htop, Scheme.Hom.appLE_comp_appLE]
  congr 1
  exact app_equation (by rw [← Category.assoc, F.toNormalization_fromNormalization, he])

private theorem root_closed (F : X ⟶ D) [IsAffineHom F] (U : D.Opens) (hU : IsAffineOpen U) :
    let i := F.toNormalization.appLE (F.fromNormalization ⁻¹ᵁ U) (F ⁻¹ᵁ U)
      (by simp [← Scheme.Hom.comp_preimage])
    ∀ x : Γ(X, F ⁻¹ᵁ U), ∀ n : ℕ, 0 < n → x ^ n ∈ Set.range i → x ∈ Set.range i := by
  let _ := (F.app U).hom.toAlgebra
  intro i x n hn hx
  obtain ⟨y, hy⟩ := hx
  apply (integral_image F U hU).2
  apply _root_.IsIntegral.of_pow hn
  rw [← hy]
  dsimp only [i]
  rw [← F.normalizationObjIso_hom_val hU]
  exact ((F.normalizationObjIso hU).hom y).property

variable [IsDomain R] [ValuationRing R] [IsAlgClosed K]

theorem chart_radical [IsReduced X] (p : D ⟶ V) (F : X ⟶ D) [IsAffineHom F] (π : X ⟶ k)
    (he : F ≫ p = π ≫ η) (U : D.Opens) (hU : IsAffineOpen U) (P : Ideal R) (hP : P.IsPrime) :
    (P.map (scalars (F.fromNormalization ≫ p) (F.fromNormalization ⁻¹ᵁ U)).hom).IsRadical := by
  let i := F.toNormalization.appLE (F.fromNormalization ⁻¹ᵁ U) (F ⁻¹ᵁ U)
    (by simp [← Scheme.Hom.comp_preimage])
  apply radical_map K _ i.hom (integral_image F U hU).1 _ (root_closed F U hU)
  intro b hb
  rw [← ConcreteCategory.comp_apply]
  rw [scalar_equation p F π he U, ConcreteCategory.comp_apply]
  exact (isUnit_iff_ne_zero.mpr
    (show algebraMap R K b ≠ 0 from fun h => hb <|
      IsFractionRing.injective R K (h.trans (map_zero _).symm))).map (scalars π (F ⁻¹ᵁ U)).hom


end WP.AlgebraicGeometry.MarkedCurves.IntegralCover
