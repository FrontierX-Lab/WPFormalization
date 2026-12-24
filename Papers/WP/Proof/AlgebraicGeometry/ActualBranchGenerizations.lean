import Papers.WP.Proof.AlgebraicGeometry.ActualBranchGoingDown

/-! Generizations lift through the integral projection of the entire model. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.IntegralCover

private theorem regular_image {A B C : Type} [CommRing A] [IsDomain A] [CommRing B] [CommRing C]
    (j : A →+* B) (i : B →+* C) (hi : Function.Injective i) (h : (i.comp j).Flat)
    (a : A) (ha : a ≠ 0) : j a ∈ nonZeroDivisors B := by
  let _ := (i.comp j).toAlgebra
  have : Module.Flat A C := h
  have : Module.IsTorsionFree A C := Module.Flat.isTorsionFree
  apply mem_nonZeroDivisors_iff_right.mpr
  intro b hb
  have he : a • i b = 0 := by
    rw [Algebra.smul_def]
    change i (j a) * i b = 0
    rw [mul_comm, ← map_mul, hb, map_zero]
  exact hi (((smul_eq_zero.mp he).resolve_left ha).trans (map_zero _).symm)

variable {X N D : Scheme.{0}} (i : X ⟶ N) [QuasiCompact i] (j : N ⟶ D)
    [IsIntegralHom j] [Flat (i ≫ j)] [IsAffineHom (i ≫ j)]

theorem chart_generalizing [IsIntegral D] (hi : i.ker = ⊥) (U : D.Opens)
    (hU : IsAffineOpen U) [Nonempty U] [IsIntegrallyClosed Γ(D, U)] :
    GeneralizingMap (Spec.map (j.app U)) := by
  have : IsSchemeTheoreticallyDominant i := ⟨hi⟩
  have hf := (i ≫ j).flat_appLE hU (hU.preimage (i ≫ j)) le_rfl
  rw [Scheme.Hom.appLE_eq_app, Scheme.Hom.comp_app, CommRingCat.hom_comp] at hf
  let _ := (j.app U).hom.toAlgebra
  have : Algebra.IsIntegral Γ(D, U) Γ(N, j ⁻¹ᵁ U) := ⟨j.isIntegral_app U hU⟩
  have h : Algebra.HasGoingDown Γ(D, U) Γ(N, j ⁻¹ᵁ U) := going_down
    (regular_image _ _ (i.app_injective _) hf)
  exact Algebra.HasGoingDown.iff_generalizingMap_primeSpectrumComap.mp h

theorem cover_generalizing [IsIntegral D] (hi : i.ker = ⊥)
    (hc : ∀ U : D.Opens, IsAffineOpen U → Nonempty U → IsIntegrallyClosed Γ(D, U)) :
    GeneralizingMap j := by
  intro x y hy
  obtain ⟨U, hU, hx, _⟩ :=
    exists_isAffineOpen_mem_and_subset (U := (⊤ : D.Opens)) (x := j x) (by simp)
  have : Nonempty U := ⟨j x, hx⟩
  have : IsIntegrallyClosed Γ(D, U) := hc U hU ‹Nonempty U›
  have hw := hU.preimage j
  obtain ⟨z, hz⟩ : x ∈ Set.range hw.fromSpec := hw.range_fromSpec.symm ▸
    (show x ∈ (j ⁻¹ᵁ U : N.Opens) from hx)
  have h₀ := IsAffineOpen.SpecMap_appLE_fromSpec j hU hw le_rfl
  rw [j.appLE_eq_app] at h₀
  have h₁ : y ⤳ (Spec.map (j.app U) ≫ hU.fromSpec) z := by
    rw [h₀, Scheme.Hom.comp_apply, hz]
    exact hy
  obtain ⟨t, ht, ht'⟩ := ((chart_generalizing i j hi U hU).comp
    hU.fromSpec.isOpenEmbedding.generalizingMap) h₁
  exact ⟨hw.fromSpec t, by rw [← hz]; exact ht.map hw.fromSpec.continuous,
    by rw [← Scheme.Hom.comp_apply, ← h₀]; exact ht'⟩


end WP.AlgebraicGeometry.MarkedCurves.IntegralCover
