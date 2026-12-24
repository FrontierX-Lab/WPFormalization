import Papers.WP.Proof.AlgebraicGeometry.ActualBranchGenerizations

/-! Finiteness of an integral, reduced, component-dominating cover over a field. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.IntegralCover

variable {D N : Scheme.{0}}

/-- A bound on geometric lifts, without a finiteness assumption on the morphism. -/
def FiniteGeometricLifts (j : N ⟶ D) : Prop :=
  ∀ (L : Type) [Field L] [IsAlgClosed L] (y : Spec (CommRingCat.of L) ⟶ D),
    {s : Spec (CommRingCat.of L) ⟶ N | s ≫ j = y}.Finite

variable (j : N ⟶ D) [IsIntegralHom j]

theorem chart_lifts (h : FiniteGeometricLifts j) {U : D.Opens} (hU : IsAffineOpen U) :
    letI := (j.app U).hom.toAlgebra
    FiniteLifts Γ(D, U) Γ(N, j ⁻¹ᵁ U) := by
  let _ := (j.app U).hom.toAlgebra
  intro L _ _ g
  have hw := hU.preimage j
  let t (f : Γ(N, j ⁻¹ᵁ U) →+* L) := Spec.map (CommRingCat.ofHom f) ≫ hw.fromSpec
  apply (h L (Spec.map (CommRingCat.ofHom g) ≫ hU.fromSpec)).of_injOn (f := t)
  · intro f hf
    have he : j.app U ≫ CommRingCat.ofHom f = CommRingCat.ofHom g :=
      CommRingCat.hom_ext hf
    have h₀ := IsAffineOpen.SpecMap_appLE_fromSpec j hU hw le_rfl
    rw [j.appLE_eq_app] at h₀
    change (_ ≫ hw.fromSpec) ≫ j = _
    rw [Category.assoc, ← h₀, ← Category.assoc, ← Spec.map_comp, he]
  intro f _ g _ hfg
  exact congrArg CommRingCat.Hom.hom (Spec.map_injective ((cancel_mono hw.fromSpec).mp hfg))

theorem chart_down (h : GeneralizingMap j) {U : D.Opens} (hU : IsAffineOpen U) :
    letI := (j.app U).hom.toAlgebra
    Algebra.HasGoingDown Γ(D, U) Γ(N, j ⁻¹ᵁ U) := by
  let _ := (j.app U).hom.toAlgebra
  have hw := hU.preimage j
  have h₀ := IsAffineOpen.SpecMap_appLE_fromSpec j hU hw le_rfl
  rw [j.appLE_eq_app] at h₀
  apply Algebra.HasGoingDown.iff_generalizingMap_primeSpectrumComap.mpr
  change GeneralizingMap (Spec.map (j.app U))
  intro x y hy
  have hh : GeneralizingMap (Spec.map (j.app U) ≫ hU.fromSpec) := by
    rw [h₀]
    exact hw.fromSpec.isOpenEmbedding.generalizingMap.comp h
  obtain ⟨t, ht, he⟩ := hh (hy.map hU.fromSpec.continuous)
  exact ⟨t, ht, hU.fromSpec.isOpenEmbedding.injective he⟩

theorem finite_of_generalizing [IsReduced N] {K : Type} [Field K] [CharZero K]
    (q : D ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType q]
    (hg : GeneralizingMap j) (h : FiniteGeometricLifts j) : IsFinite j := by
  refine ⟨fun U hU => ?_⟩
  let _ := (j.app U).hom.toAlgebra
  let a := scalars q U
  let _ := a.hom.toAlgebra
  have : Algebra.FiniteType K Γ(D, U) :=
    (q.finiteType_appLE (isAffineOpen_top _) hU (by simp)).comp
      (.of_surjective _ (ConcreteCategory.bijective_of_isIso
        (Scheme.ΓSpecIso (CommRingCat.of K)).inv).surjective)
  have : Algebra.IsIntegral Γ(D, U) Γ(N, j ⁻¹ᵁ U) := ⟨j.isIntegral_app U hU⟩
  have : Algebra.HasGoingDown Γ(D, U) Γ(N, j ⁻¹ᵁ U) := chart_down j hg hU
  exact (chart_lifts j h hU).of_reduced K


end WP.AlgebraicGeometry.MarkedCurves.IntegralCover
